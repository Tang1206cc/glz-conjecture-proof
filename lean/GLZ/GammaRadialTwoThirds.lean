module

public import GLZ.GammaRadialQuarterTail

/-! A Gamma cutoff at two thirds of the mean and an affine lower
projection whose integral is known exactly. -/

@[expose] public section

namespace GLZ.GammaExpectation

open Complex Set Filter MeasureTheory GLZ.RationalIntervals

private theorem gamma_two_thirds_exp_ratio :
    Real.exp (1/3)*(2/3) ≤ 931/1000 := by
  have H := (expHornerBound_contains (q := 1/3) (by decide +kernel)).2
  have Q : (expHornerBound (1/3)).upper ≤ (2793/2000:ℚ) := by decide +kernel
  have R := (Rat.cast_le (K := ℝ)).mpr Q
  push_cast at H R
  linarith only [H.trans R]

theorem gammaRadial_two_thirds_inverse_weighted_bound {m ρ : ℝ} (hm : 400 ≤ m) (hρ : 0 < ρ) :
    (∫ t in Ioc (0:ℝ) ((2/3)*m/ρ), gammaRadialWeight m ρ t*(ρ*t/m)^(-2:ℝ)) ≤
      5*gammaRadialMass m ρ*(931/1000:ℝ)^m := by
  apply gammaRadial_fraction_inverse_weighted_bound hm hρ (by norm_num) (by norm_num) (by norm_num)
  convert gamma_two_thirds_exp_ratio using 1 <;> ring

private theorem gammaRadial_first_moment_kernel {m ρ t : ℝ} (ht : 0 < t) :
    gammaRadialWeight m ρ t*(ρ*t/m) = (ρ/m)*gammaRadialWeight (m+1) ρ t := by
  unfold gammaRadialWeight
  rw [show m+1-1 = (m-1)+1 by ring,Real.rpow_add ht,Real.rpow_one]
  ring

private theorem gammaRadial_mean_integrable {m ρ : ℝ} (hm : 0 < m) (hρ : 0 < ρ) :
    IntegrableOn (fun t => gammaRadialWeight m ρ t*(ρ*t/m)) (Ioi 0) := by
  have H : IntegrableOn (fun t => (ρ/m)*gammaRadialWeight (m+1) ρ t) (Ioi 0) :=
    (gammaRadialWeight_integrable (show 0 < m+1 by positivity) hρ).const_mul _
  refine H.congr_fun ?_ measurableSet_Ioi
  exact fun t ht => (gammaRadial_first_moment_kernel (show 0 < t from ht)).symm

private theorem integral_gammaRadial_mean {m ρ : ℝ} (hm : 0 < m) (hρ : 0 < ρ) :
    (∫ t in Ioi (0:ℝ), gammaRadialWeight m ρ t*(ρ*t/m)) = gammaRadialMass m ρ := by
  calc
    _ = ∫ t in Ioi (0:ℝ), (ρ/m)*gammaRadialWeight (m+1) ρ t := by
      exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => gammaRadial_first_moment_kernel (show 0 < t from ht))
    _ = _ := by
      rw [integral_const_mul,integral_gammaRadialWeight (show 0 < m+1 by positivity) hρ]
      unfold gammaRadialMass
      rw [Real.Gamma_add_one hm.ne',Real.rpow_add hρ,Real.rpow_one]
      field_simp [hm.ne',hρ.ne',(Real.rpow_pos_of_pos hρ m).ne']

theorem gammaRadial_two_thirds_affine_projection {m ρ D C : ℝ} (hm : 400 ≤ m) (hρ : 0 < ρ)
    (hD : 0 ≤ D) (hC : 0 ≤ C) {F : ℝ → ℂ}
    (iF : IntegrableOn (fun t => (gammaRadialWeight m ρ t:ℂ)*F t) (Ioi 0))
    (lo : ∀ t ∈ Ioc (0:ℝ) ((2/3)*m/ρ), ‖F t‖ ≤ C*(ρ*t/m)^(-2:ℝ))
    (hi : ∀ t ∈ Ioi ((2/3)*m/ρ), D*(1-(ρ*t/m)/4) ≤ (F t).re) :
    ((3/4)*D-(C+D)*5*(931/1000:ℝ)^m)*gammaRadialMass m ρ ≤
      (∫ t in Ioi (0:ℝ), (gammaRadialWeight m ρ t:ℂ)*F t).re := by
  let T := (2/3:ℝ)*m/ρ
  let U (t : ℝ) := ρ*t/m
  let w := gammaRadialWeight m ρ
  let A (t : ℝ) := D*(1-U t/4)
  let G (t : ℝ) := F t-(A t:ℂ)
  have mp : 0 < m := by linarith only [hm]
  have mp₂ : 0 < m-2 := by linarith only [hm]
  have tp : 0 < T := by unfold T; positivity
  have iw : IntegrableOn w (Ioi 0) := gammaRadialWeight_integrable mp hρ
  have iu : IntegrableOn (fun t => w t*U t) (Ioi 0) := gammaRadial_mean_integrable mp hρ
  have Aeq : (fun t => w t*A t) = (fun t => D*(w t-(1/4)*(w t*U t))) := by
    funext t
    unfold A
    ring
  have iA : IntegrableOn (fun t => w t*A t) (Ioi 0) := by
    rw [Aeq]
    exact (iw.sub (iu.const_mul _)).const_mul _
  have ia : IntegrableOn (fun t => (w t:ℂ)*(A t:ℂ)) (Ioi 0) := by
    simpa only [IntegrableOn,ofRealCLM_apply,ofReal_mul] using Complex.ofRealCLM.integrable_comp iA
  have iG : IntegrableOn (fun t => (w t:ℂ)*G t) (Ioi 0) := by
    refine (iF.sub ia).congr_fun ?_ measurableSet_Ioi
    intro t _
    change (w t:ℂ)*F t-(w t:ℂ)*(A t:ℂ) = (w t:ℂ)*G t
    simp only [G,mul_sub]
  have IA : (∫ t in Ioi (0:ℝ), w t*A t) = (3/4)*D*gammaRadialMass m ρ := by
    rw [Aeq,integral_const_mul,integral_sub iw (iu.const_mul _),integral_const_mul]
    change D*((∫ t in Ioi (0:ℝ), gammaRadialWeight m ρ t) -
      (1/4)*(∫ t in Ioi (0:ℝ), gammaRadialWeight m ρ t*(ρ*t/m))) = _
    rw [integral_gammaRadialWeight mp hρ,integral_gammaRadial_mean mp hρ]
    ring
  have JA : (∫ t in Ioi (0:ℝ), (w t:ℂ)*(A t:ℂ)).re = (3/4)*D*gammaRadialMass m ρ := by
    have R := Complex.reCLM.integral_comp_comm ia
    simpa only [Complex.reCLM_apply,← ofReal_mul,ofReal_re,IA] using R.symm
  have iV : IntegrableOn (fun t => w t*(U t)^(-2:ℝ)) (Ioc 0 T) := by
    have H : IntegrableOn (fun t => (m/ρ)^2*gammaRadialWeight (m-2) ρ t) (Ioi 0) :=
      (gammaRadialWeight_integrable mp₂ hρ).const_mul _
    exact (H.mono_set Ioc_subset_Ioi_self).congr_fun
      (fun t ht => (gammaRadial_mean_inverse_kernel mp hρ ht.1).symm) measurableSet_Ioc
  have u01 (t : ℝ) (ht : t ∈ Ioc 0 T) : 0 < U t ∧ U t ≤ 1 := by
    refine ⟨div_pos (mul_pos hρ ht.1) mp,?_⟩
    have H := (le_div_iff₀ hρ).mp ht.2
    exact (div_le_one mp).mpr (by change t*ρ ≤ (2/3)*m at H; linarith only [H,mp])
  have V (t : ℝ) (ht : t ∈ Ioc 0 T) : 1 ≤ (U t)^(-2:ℝ) := by
    rw [← Real.one_rpow (-2:ℝ)]
    exact Real.rpow_le_rpow_of_nonpos (u01 t ht).1 (u01 t ht).2 (by norm_num)
  have lG (t : ℝ) (ht : t ∈ Ioc 0 T) : ‖G t‖ ≤ (C+D)*(U t)^(-2:ℝ) := by
    have a₀ : 0 ≤ 1-U t/4 := by linarith only [(u01 t ht).2]
    have a₁ : 1-U t/4 ≤ 1 := by linarith only [(u01 t ht).1]
    have a := (mul_le_mul_of_nonneg_left a₁ hD).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (V t ht) hD)
    calc
      _ ≤ ‖F t‖+‖(A t:ℂ)‖ := norm_sub_le _ _
      _ ≤ C*(U t)^(-2:ℝ)+D*(U t)^(-2:ℝ) := by
        rw [norm_real,Real.norm_of_nonneg (mul_nonneg hD a₀)]
        exact add_le_add (lo t ht) a
      _ = _ := (add_mul _ _ _).symm
  have hG (t : ℝ) (ht : t ∈ Ioi T) : 0 ≤ (G t).re := by
    simpa only [G,sub_re,ofReal_re,sub_nonneg] using hi t ht
  have E : (∫ t in Ioc (0:ℝ) T, w t*(U t)^(-2:ℝ)) ≤
      (5*(931/1000:ℝ)^m)*gammaRadialMass m ρ :=
    (gammaRadial_two_thirds_inverse_weighted_bound hm hρ).trans_eq (by ring)
  have P := gammaRadial_projection_lower_of_tail mp hρ tp (le_refl (0:ℝ)) (add_nonneg hC hD)
    iG iV V E lG hG
  simp only [zero_add,zero_sub,G,mul_sub] at P
  change _ ≤ (∫ t in Ioi (0:ℝ), (w t:ℂ)*F t-(w t:ℂ)*(A t:ℂ)).re at P
  rw [integral_sub iF ia,sub_re,JA] at P
  nlinarith only [P]

theorem gammaRadial_two_thirds_tail_coefficient {N : ℕ} (hN : 400 ≤ N) :
    5*301*((N:ℝ)+3/2)*(931/1000:ℝ)^((N:ℝ)+1/2) < 1/1000000 := by
  have step (n : ℕ) (hn : 400 ≤ n) :
      ((n:ℝ)+1+3/2)*(931/1000:ℝ) ≤ (n:ℝ)+3/2 := by
    have e : (400:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [e]
  have base : (5*301*((400:ℝ)+3/2))*(931/1000:ℝ)^400 < 1/1000000 := by
    rw [show (400:ℕ) = 20*20 by decide,pow_mul]
    have H := pow_le_pow_left₀ (show 0 ≤ (931/1000:ℝ)^20 by positivity)
      (show (931/1000:ℝ)^20 ≤ 6/25 by norm_num) 20
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left H (by norm_num)) (by norm_num)
  have H : 5*301*((N:ℝ)+3/2)*(931/1000:ℝ)^N < 1/1000000 := by
    induction N, hN using Nat.le_induction with
    | base => exact base
    | succ n hn ih =>
      rw [Nat.cast_succ,pow_succ]
      calc
        _ = 5*301*(((n:ℝ)+1+3/2)*(931/1000:ℝ))*(931/1000:ℝ)^n := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (step n hn) (by norm_num)) (by positivity)
        _ < _ := ih
  apply lt_of_le_of_lt _ H
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)) (by positivity)

end GLZ.GammaExpectation
