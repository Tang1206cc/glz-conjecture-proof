module

public import GLZ.BinetRationalUpper

/-! Differentiating the rational Binet representation replaces its
quadratic denominator by a cubic denominator. -/

@[expose] public section

namespace GLZ.Binet

open Complex Set MeasureTheory Metric Filter
open scoped Topology

private theorem rationalKernel_derivative (x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w : ℂ => (periodicWeight x:ℂ)/(w+(x:ℂ))^2)
      ((-2:ℂ)*((periodicWeight x:ℂ)/(z+(x:ℂ))^3)) z := by
  have ne : z+(x:ℂ) ≠ 0 := by
    intro e
    have h := congrArg im e
    simp only [add_im,ofReal_im,add_zero,zero_im] at h
    exact hz.ne' h
  have D := (((hasDerivAt_id z).add_const (x:ℂ)).pow 2).inv (pow_ne_zero 2 ne)
  have H := D.const_mul (periodicWeight x:ℂ)
  have e : (fun w : ℂ => (periodicWeight x:ℂ)*((w+(x:ℂ))^2)⁻¹) =
      fun w => (periodicWeight x:ℂ)/(w+(x:ℂ))^2 := by
    funext w
    rw [div_eq_mul_inv]
  change HasDerivAt (fun w : ℂ => (periodicWeight x:ℂ)*((w+(x:ℂ))^2)⁻¹) _ z at H
  rw [e] at H
  convert H using 1
  simp only [id_eq,Pi.pow_apply,show (2-1:ℕ) = 1 by decide,pow_one,mul_one,Nat.cast_ofNat]
  field_simp [ne] <;> ring

theorem rationalBinet_deriv {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt rationalBinet
      ((-2:ℂ)*(∫ x in Ioi (0:ℝ), (periodicWeight x:ℂ)/(z+(x:ℂ))^3)) z := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let F (w : ℂ) (x : ℝ) := (periodicWeight x:ℂ)/(w+(x:ℂ))^2
  let G (w : ℂ) (x : ℝ) := (-2:ℂ)*((periodicWeight x:ℂ)/(w+(x:ℂ))^3)
  have M (w : ℂ) : Measurable (F w) := by
    unfold F
    exact (continuous_ofReal.measurable.comp periodicWeight_measurable).div (by fun_prop)
  have MG (w : ℂ) : Measurable (G w) := by
    unfold G
    exact ((continuous_ofReal.measurable.comp periodicWeight_measurable).div
      (by fun_prop : Measurable (fun x : ℝ => (w+(x:ℂ))^3))).const_mul _
  obtain ⟨d,dp,B,iB,wp,H⟩ := rationalBinet_near_majorant hz (j := 3) (by decide)
  let S := ball z (2*d)
  have hS : S ∈ 𝓝 z := Metric.ball_mem_nhds _ (by positivity)
  have D : ∀ᵐ x ∂μ, ∀ w ∈ S, HasDerivAt (fun u => F u x) (G w x) w :=
    Eventually.of_forall (fun x w hw => rationalKernel_derivative x (wp w hw))
  have b : ∀ᵐ x ∂μ, ∀ w ∈ S, ‖G w x‖ ≤ 2*B x := by
    filter_upwards [ae_restrict_mem (s := Ioi (0:ℝ)) (μ := volume) measurableSet_Ioi] with x hx w hw
    unfold G
    rw [norm_mul,norm_neg,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left (H x hx w hw) (by norm_num)
  have e := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    (Eventually.of_forall fun w => (M w).aestronglyMeasurable)
    (rationalBinet_integrable hz) (MG z).aestronglyMeasurable b (iB.const_mul 2) D).2
  change HasDerivAt rationalBinet (∫ x, G z x ∂μ) z at e
  unfold G at e
  rwa [integral_const_mul] at e

end GLZ.Binet
