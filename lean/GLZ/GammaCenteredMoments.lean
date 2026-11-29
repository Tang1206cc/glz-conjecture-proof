module

public import GLZ.GammaMomentBounds

/-! Fourth centered moments of the mean-normalized Gamma variable.
The same expansion also supplies the required absolute integrability. -/

@[expose] public section

namespace GLZ.GammaExpectation

open Set MeasureTheory

private noncomputable def momentExpansion (m p t : ℝ) : ℝ :=
  let U := t/m
  density m t*U^((p+3)+1) - 4*(density m t*U^((p+2)+1)) +
    6*(density m t*U^((p+1)+1)) - 4*(density m t*U^(p+1)) + density m t*U^p

private theorem momentExpansion_eq {m p t : ℝ} (hm : 0 < m) (ht : 0 < t) :
    momentExpansion m p t = density m t*(t/m)^p*(t/m-1)^4 := by
  let u := t/m
  have up : 0 < u := div_pos ht hm
  have E (k : ℕ) : u^(p+(k:ℝ)) = u^p*u^k := by
    rw [Real.rpow_add up,Real.rpow_natCast]
  change density m t*u^((p+3)+1)-4*(density m t*u^((p+2)+1))+
    6*(density m t*u^((p+1)+1))-4*(density m t*u^(p+1))+
    density m t*u^p = density m t*u^p*(u-1)^4
  have F (k : ℕ) : u^(p+(k:ℝ)+1) = u^p*u^(k+1) := by
    rw [add_assoc,← Nat.cast_succ, E]
  have f₃ : u^((p+3)+1) = u^p*u^4 := by simpa only [Nat.cast_ofNat] using F 3
  have f₂ : u^((p+2)+1) = u^p*u^3 := by simpa only [Nat.cast_ofNat] using F 2
  have f₁ : u^((p+1)+1) = u^p*u^2 := by simpa only [Nat.cast_one] using F 1
  have f₀ : u^(p+1) = u^p*u := by simpa only [Nat.cast_one,pow_one] using E 1
  rw [f₃,f₂,f₁,f₀]
  ring

theorem unit_centered_four {m p : ℝ} (hm : 0 < m) (hp : 0 < m+p) :
    let f := fun t => density m t*(t/m)^p*(t/m-1)^4
    IntegrableOn f (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), f t) =
      unitMoment m p *
        (3*m^2+(6*p^2+14*p+6)*m+p*(p+1)*(p+2)*(p+3))/m^4 := by
  let F (q t : ℝ) := density m t*(t/m)^q
  let f (t : ℝ) := density m t*(t/m)^p*(t/m-1)^4
  have e (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : momentExpansion m p t = f t :=
    momentExpansion_eq hm ht
  have p₁ : 0 < m+(p+1) := by linarith
  have p₂ : 0 < m+(p+1+1) := by linarith
  have p₃ : 0 < m+(p+2+1) := by linarith
  have p₄ : 0 < m+(p+3+1) := by linarith
  have i₀ : IntegrableOn (F p) (Ioi 0) := unit_power_integrable hm hp
  have i₁ : IntegrableOn (F (p+1)) (Ioi 0) := unit_power_integrable hm p₁
  have i₂ : IntegrableOn (F (p+1+1)) (Ioi 0) := unit_power_integrable hm p₂
  have i₃ : IntegrableOn (F (p+2+1)) (Ioi 0) := unit_power_integrable hm p₃
  have i₄ : IntegrableOn (F (p+3+1)) (Ioi 0) := unit_power_integrable hm p₄
  have e₃ : IntegrableOn (fun t => F (p+3+1) t-4*F (p+2+1) t) (Ioi 0) :=
    i₄.sub (i₃.const_mul 4)
  have e₂ : IntegrableOn (fun t => F (p+3+1) t-4*F (p+2+1) t+6*F (p+1+1) t) (Ioi 0) :=
    e₃.add (i₂.const_mul 6)
  have e₁ : IntegrableOn (fun t => F (p+3+1) t-4*F (p+2+1) t+6*F (p+1+1) t-4*F (p+1) t)
      (Ioi 0) := e₂.sub (i₁.const_mul 4)
  have e₀ : IntegrableOn (momentExpansion m p) (Ioi 0) := e₁.add i₀
  change IntegrableOn f (Ioi 0) ∧ _
  refine ⟨e₀.congr ((ae_restrict_mem measurableSet_Ioi).mono e),?_⟩
  change (∫ t in Ioi (0:ℝ), f t) = _
  rw [← setIntegral_congr_fun measurableSet_Ioi e]
  change (∫ t in Ioi (0:ℝ), F (p+3+1) t-4*F (p+2+1) t+
    6*F (p+1+1) t-4*F (p+1) t+F p t) = _
  rw [integral_add e₁ i₀,integral_sub e₂ (i₁.const_mul 4),integral_add e₃ (i₂.const_mul 6),
    integral_sub i₄ (i₃.const_mul 4),integral_const_mul,integral_const_mul,integral_const_mul]
  unfold F
  rw [integral_unit_power hm p₄,integral_unit_power hm p₃,integral_unit_power hm p₂,
    integral_unit_power hm p₁,integral_unit_power hm hp]
  have p₃' : 0 < m+(p+3) := by linarith
  rw [unitMoment_recurrence hm p₃']
  simp only [show p+3 = p+1+1+1 by ring,show p+2+1 = p+1+1+1 by ring]
  rw [unitMoment_recurrence hm p₂,unitMoment_recurrence hm p₁,unitMoment_recurrence hm hp]
  field_simp [hm.ne']
  ring

theorem unitMoment_le_103_extended {m p : ℝ} (hm : 401 ≤ m) (hp : p ∈ Icc (-3:ℝ) 2) :
    unitMoment m p ≤ 103/100 := by
  rcases le_or_gt p 1 with h | h
  · exact unitMoment_le_103 hm ⟨hp.1,h⟩
  have mp : 0 < m := by linarith
  have q : p-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith only [hp.2]⟩
  have P := unitMoment_le_one mp q
  have R := unitMoment_recurrence mp (p := p-1) (by linarith)
  rw [sub_add_cancel] at R
  have Q : (m+(p-1))/m ≤ 103/100 := by
    apply (div_le_iff₀ mp).mpr
    linarith only [hm,hp.2]
  rw [R]
  exact (mul_le_of_le_one_right (by positivity : 0 ≤ (m+(p-1))/m) P).trans Q

end GLZ.GammaExpectation
