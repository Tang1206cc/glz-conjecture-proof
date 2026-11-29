module

public import GLZ.GammaRadialProjection
public import GLZ.RationalExpHorner

/-! A tilted Gamma bound controls the region below three quarters of
the mean, with the inverse square of the radius in mean units. -/

@[expose] public section

namespace GLZ.GammaExpectation

open Set Filter MeasureTheory GLZ.RationalIntervals

theorem gammaRadialMass_rate_change (m : ℝ) {ρ σ : ℝ} (hp : 0 < ρ) (hs : 0 < σ) :
    gammaRadialMass m σ = (ρ/σ)^m*gammaRadialMass m ρ := by
  rw [gammaRadialMass,gammaRadialMass,Real.div_rpow hp.le hs.le]
  field_simp [(Real.rpow_pos_of_pos hp m).ne',(Real.rpow_pos_of_pos hs m).ne']

theorem gammaRadial_mean_inverse_kernel {m ρ : ℝ} (mp : 0 < m) (hp : 0 < ρ) {t : ℝ} (tp : 0 < t) :
    gammaRadialWeight m ρ t*(ρ*t/m)^(-2:ℝ) =
      (m/ρ)^2*gammaRadialWeight (m-2) ρ t := by
  have P : 0 ≤ ρ*t/m := by positivity
  have e : (ρ*t/m)^(-2:ℝ) = (m/ρ)^2*t^(-2:ℝ) := by
    rw [Real.rpow_neg P,Real.rpow_two,Real.rpow_neg tp.le,Real.rpow_two]
    field_simp [mp.ne',hp.ne',tp.ne']
  rw [e,mul_left_comm,gammaRadial_inverse_two_kernel tp]

private theorem gamma_quarter_exp_ratio :
    Real.exp (1/4)*(3/4) ≤ 193/200 := by
  have E := (expHornerBound_contains (q := 1/4) (by decide +kernel)).2
  have b : (expHornerBound (1/4)).upper ≤ (193/150:ℚ) := by decide +kernel
  have B := (Rat.cast_le (K := ℝ)).mpr b
  push_cast at E B
  linarith only [E.trans B]

theorem gammaRadial_fraction_inverse_weighted_bound {m ρ q C E : ℝ} (hm : 400 ≤ m) (hρ : 0 < ρ)
    (hq : 0 < q) (hq₁ : q ≤ 1) (hC : 2*(q^2)⁻¹ ≤ C) (hE : Real.exp (1-q)*q ≤ E) :
    (∫ t in Ioc (0:ℝ) (q*m/ρ), gammaRadialWeight m ρ t*(ρ*t/m)^(-2:ℝ)) ≤
      C*gammaRadialMass m ρ*E^m := by
  let T := q*m/ρ
  let L := Ioc (0:ℝ) T
  let σ := ρ/q
  let F := gammaRadialWeight (m-2) ρ
  let G (t : ℝ) := Real.exp ((1-q)*m)*gammaRadialWeight (m-2) σ t
  let M := gammaRadialMass m ρ
  have mp : 0 < m := by linarith only [hm]
  have mr : 2 < m := by linarith only [hm]
  have mp₂ : 0 < m-2 := sub_pos.mpr mr
  have s₀ : 0 < σ := by unfold σ; positivity
  have iF : IntegrableOn F (Ioi 0) := gammaRadialWeight_integrable mp₂ hρ
  have iG : IntegrableOn G (Ioi 0) := (gammaRadialWeight_integrable mp₂ s₀).const_mul _
  have sub : L ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have b (hu : q ≤ 1) : (∫ t in L, F t) ≤ Real.exp ((1-q)*m)*gammaRadialMass (m-2) σ := by
    calc
      _ ≤ ∫ t in L, G t := by
        apply setIntegral_mono_on (iF.mono_set sub) (iG.mono_set sub) measurableSet_Ioc
        intro t ht
        have e := (le_div_iff₀ hρ).mp ht.2
        have ep : -ρ*t ≤ (1-q)*m+(-σ*t) := by
          apply le_of_mul_le_mul_right _ hq
          have E := mul_le_mul_of_nonneg_left (show t*ρ ≤ q*m from e) (sub_nonneg.mpr hu)
          have S : σ*q = ρ := div_mul_cancel₀ _ hq.ne'
          calc
            (-ρ*t)*q = -(ρ*t*q) := by ring
            _ ≤ (1-q)*m*q-ρ*t := by nlinarith only [E]
            _ = _ := by rw [show ((1-q)*m+(-σ*t))*q = (1-q)*m*q-(σ*q)*t by ring,S]
        unfold F G gammaRadialWeight
        rw [mul_left_comm,← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ep) (Real.rpow_nonneg ht.1.le _)
      _ ≤ ∫ t in Ioi (0:ℝ), G t := by
        apply setIntegral_mono_set iG _ (Eventually.of_forall (fun _ ht => sub ht))
        filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with t ht
        unfold G gammaRadialWeight
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)
      _ = _ := by unfold G; rw [integral_const_mul,integral_gammaRadialWeight mp₂ s₀]
  have e :
      (∫ t in L, gammaRadialWeight m ρ t*(ρ*t/m)^(-2:ℝ)) = (m/ρ)^2*(∫ t in L, F t) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => gammaRadial_mean_inverse_kernel mp hρ ht.1)
  have ratio : ρ/σ = q := by unfold σ; field_simp [hρ.ne']
  have eq : (m/ρ)^2*(Real.exp ((1-q)*m)*gammaRadialMass (m-2) σ) =
      (m^2/((m-1)*(m-2)))*(q^2)⁻¹*M*(Real.exp (1-q)*q)^m := by
    unfold M
    rw [gammaRadialMass_rate_change (m-2) hρ s₀,ratio,gammaRadial_inverse_two_mass mr hρ]
    rw [Real.rpow_sub hq,Real.rpow_two,Real.exp_mul,Real.mul_rpow (Real.exp_pos _).le hq.le]
    field_simp [hρ.ne',hq.ne',show m-1 ≠ 0 by linarith,mp₂.ne']
  have r : m^2/((m-1)*(m-2)) ≤ 2 := by
    have a : 0 < (m-1)*(m-2) := mul_pos (by linarith only [hm]) mp₂
    apply (div_le_iff₀ a).mpr
    have B : 0 ≤ m-6 := by linarith only [hm]
    nlinarith only [mul_nonneg mp.le B]
  change (∫ t in L, gammaRadialWeight m ρ t*(ρ*t/m)^(-2:ℝ)) ≤ _
  rw [e]
  apply (mul_le_mul_of_nonneg_left (b hq₁) (sq_nonneg _)).trans
  rw [eq]
  have P : 0 ≤ M := (gammaRadialMass_pos mp hρ).le
  have K : m^2/((m-1)*(m-2))*(q^2)⁻¹ ≤ C :=
    (mul_le_mul_of_nonneg_right r (by positivity)).trans hC
  exact mul_le_mul (mul_le_mul_of_nonneg_right K P)
    (Real.rpow_le_rpow (by positivity) hE mp.le) (by positivity)
    (mul_nonneg ((by positivity : 0 ≤ 2*(q^2)⁻¹).trans hC) P)

theorem gammaRadial_quarter_inverse_weighted_bound {m ρ : ℝ} (hm : 400 ≤ m) (hρ : 0 < ρ) :
    (∫ t in Ioc (0:ℝ) (3*m/(4*ρ)), gammaRadialWeight m ρ t*(ρ*t/m)^(-2:ℝ)) ≤
      4*gammaRadialMass m ρ*(193/200:ℝ)^m := by
  have e : (3/4:ℝ)*m/ρ = 3*m/(4*ρ) := by ring
  simpa only [e] using gammaRadial_fraction_inverse_weighted_bound hm hρ
    (q := 3/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num <;> exact gamma_quarter_exp_ratio)

theorem gammaRadial_quarter_projection_lower {m ρ α C : ℝ} (hm : 400 ≤ m) (hρ : 0 < ρ)
    (hα : 0 ≤ α) (hC : 0 ≤ C) {F : ℝ → ℂ}
    (iF : IntegrableOn (fun t => (gammaRadialWeight m ρ t:ℂ)*F t) (Ioi 0))
    (lo : ∀ t ∈ Ioc (0:ℝ) (3*m/(4*ρ)), ‖F t‖ ≤ C*(ρ*t/m)^(-2:ℝ))
    (hi : ∀ t ∈ Ioi (3*m/(4*ρ)), α ≤ (F t).re) :
    (α-(α+C)*4*(193/200:ℝ)^m)*gammaRadialMass m ρ ≤
      (∫ t in Ioi (0:ℝ), (gammaRadialWeight m ρ t:ℂ)*F t).re := by
  let T := 3*m/(4*ρ)
  have mp : 0 < m := by linarith only [hm]
  have tp : 0 < T := by unfold T; positivity
  have iV : IntegrableOn (fun t => gammaRadialWeight m ρ t*(ρ*t/m)^(-2:ℝ)) (Ioc 0 T) := by
    have iW : IntegrableOn (fun t => (m/ρ)^2*gammaRadialWeight (m-2) ρ t) (Ioi 0) :=
      (gammaRadialWeight_integrable (show 0 < m-2 by linarith only [hm]) hρ).const_mul _
    exact (iW.mono_set Ioc_subset_Ioi_self).congr_fun
      (fun t ht => (gammaRadial_mean_inverse_kernel mp hρ ht.1).symm) measurableSet_Ioc
  have V (t : ℝ) (ht : t ∈ Ioc 0 T) : 1 ≤ (ρ*t/m)^(-2:ℝ) := by
    have E : ρ*t/m ≤ 1 := by
      have P := (le_div_iff₀ (show 0 < 4*ρ by positivity)).mp ht.2
      exact (div_le_one mp).mpr (by linarith only [P,mp])
    rw [← Real.one_rpow (-2:ℝ)]
    exact Real.rpow_le_rpow_of_nonpos (div_pos (mul_pos hρ ht.1) mp) E (by norm_num)
  have B : (∫ t in Ioc (0:ℝ) T, gammaRadialWeight m ρ t*(ρ*t/m)^(-2:ℝ)) ≤
      (4*(193/200:ℝ)^m)*gammaRadialMass m ρ :=
    (gammaRadial_quarter_inverse_weighted_bound hm hρ).trans_eq (by ring)
  simpa only [← mul_assoc] using gammaRadial_projection_lower_of_tail mp hρ tp hα hC iF iV V B lo hi

end GLZ.GammaExpectation
