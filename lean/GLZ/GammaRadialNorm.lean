module

public import GLZ.GammaRadialProjection

/-! A full Gamma moment bound for amplitudes with an inverse-square
singularity at the origin. -/

@[expose] public section

namespace GLZ.GammaExpectation

open Complex Set MeasureTheory

theorem norm_integral_le_gammaRadial_envelope {m ρ C : ℝ} (hm : 2 < m) (hρ : 0 < ρ)
    {F : ℝ → ℂ} (hF : ∀ t, 0 < t → ‖F t‖ ≤ C*(gammaRadialWeight m ρ t*(1+t^(-2:ℝ)))) :
    ‖∫ t in Ioi (0:ℝ), F t‖ ≤
      C*(gammaRadialMass m ρ+gammaRadialMass (m-2) ρ) := by
  let w := gammaRadialWeight m ρ
  let v (t : ℝ) := w t*(1+t^(-2:ℝ))
  have iw := gammaRadialWeight_integrable (zero_lt_two.trans hm) hρ
  have i₂ := gammaRadialWeight_integrable (sub_pos.mpr hm) hρ
  have iv : IntegrableOn v (Ioi 0) := gammaRadial_inverse_two_weight_integrable hm hρ
  have V : (∫ t in Ioi (0:ℝ), v t) = gammaRadialMass m ρ+gammaRadialMass (m-2) ρ := by
    rw [← integral_gammaRadialWeight (zero_lt_two.trans hm) hρ,
      ← integral_gammaRadialWeight (sub_pos.mpr hm) hρ,← integral_add iw i₂]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    unfold v w
    rw [mul_add,mul_one,gammaRadial_inverse_two_kernel (show 0 < t from ht)]
  rw [← V,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => norm_nonneg _))
    (iv.const_mul C)
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  exact hF t ht

theorem norm_gammaRadialIntegral_le {m ρ C : ℝ} (hm : 2 < m) (hρ : 0 < ρ)
    {F : ℝ → ℂ} (hF : ∀ t, 0 < t → ‖F t‖ ≤ C*(1+t^(-2:ℝ))) :
    ‖∫ t in Ioi (0:ℝ), (gammaRadialWeight m ρ t:ℂ)*F t‖ ≤
      C*(gammaRadialMass m ρ+gammaRadialMass (m-2) ρ) := by
  apply norm_integral_le_gammaRadial_envelope hm hρ
  intro t ht
  let w := gammaRadialWeight m ρ
  have W : 0 ≤ w t := mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  change ‖(w t:ℂ)*F t‖ ≤ C*(w t*(1+t^(-2:ℝ)))
  rw [norm_mul,norm_real,Real.norm_of_nonneg W]
  calc
    _ ≤ w t*(C*(1+t^(-2:ℝ))) := mul_le_mul_of_nonneg_left (hF t ht) W
    _ = _ := by ring

end GLZ.GammaExpectation
