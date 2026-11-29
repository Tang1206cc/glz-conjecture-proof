module

public import GLZ.BinetKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The Laplace integrals of the Binet kernel and their holomorphic
derivatives on the right half-plane. -/

@[expose] public section

namespace GLZ.Binet

open Complex MeasureTheory Set Filter
open scoped Topology

noncomputable def density (j : ℕ) (t : ℝ) : ℝ := (kernel t/t)*t^j

noncomputable def integrand (j : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  (density j t:ℂ)*Complex.exp (-z*(t:ℂ))

noncomputable def moment (j : ℕ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), integrand j z t

noncomputable def realMoment (j : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), density j t*Real.exp (-x*t)

private theorem density_nonneg (j : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ density j t :=
  mul_nonneg (div_nonneg (kernel_nonneg ht) ht.le) (pow_nonneg ht.le _)

private theorem density_bound (j : ℕ) {t : ℝ} (ht : 0 < t) :
    density j t ≤ (1/12)*t^j :=
  mul_le_mul_of_nonneg_right (kernel_div_le ht) (pow_nonneg ht.le _)

private theorem density_measurable (j : ℕ) : Measurable (density j) := by
  unfold density kernel auxKernel
  fun_prop

private theorem integrand_measurable (j : ℕ) (z : ℂ) : Measurable (integrand j z) := by
  exact (continuous_ofReal.measurable.comp (density_measurable j)).mul
    (by fun_prop : Measurable (fun t : ℝ => Complex.exp (-z*(t:ℂ))))

private theorem major_integrable {d : ℝ} (hd : 0 < d) (j : ℕ) :
    IntegrableOn (fun t : ℝ => (1/12:ℝ)*t^j*Real.exp (-d*t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (j:ℝ)) (p := 1) (b := d)
    (neg_one_lt_zero.trans_le (Nat.cast_nonneg _)) (by norm_num) hd
  simp only [Real.rpow_natCast, Real.rpow_one] at h
  simpa only [IntegrableOn, mul_assoc] using (h.const_mul (1/12:ℝ))

private theorem integrand_bound {d : ℝ} {z : ℂ} (hz : d ≤ z.re) (j : ℕ) {t : ℝ}
    (ht : 0 < t) : ‖integrand j z t‖ ≤ (1/12:ℝ)*t^j*Real.exp (-d*t) := by
  rw [integrand, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (density_nonneg j ht), Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul (density_bound j ht)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz) ht.le))
    (Real.exp_pos _).le (by positivity)

theorem integrand_integrable {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    IntegrableOn (integrand j z) (Ioi 0) :=
  (major_integrable hz j).mono' (integrand_measurable j z).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => integrand_bound le_rfl j ht)

theorem real_integrand_integrable {x : ℝ} (hx : 0 < x) (j : ℕ) :
    IntegrableOn (fun t => density j t*Real.exp (-x*t)) (Ioi 0) := by
  apply (major_integrable hx j).mono'
  · exact ((density_measurable j).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (density_nonneg j ht) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (density_bound j ht) (Real.exp_pos _).le

private theorem integrand_deriv (j : ℕ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun w => integrand j w t) (-integrand (j+1) z t) z := by
  have lin : HasDerivAt (fun w : ℂ => -w*(t:ℂ)) (-(t:ℂ)) z := by
    simpa using ((hasDerivAt_id z).neg.mul_const (t:ℂ))
  have h := ((Complex.hasDerivAt_exp _).comp z lin).const_mul (density j t:ℂ)
  have e : -integrand (j+1) z t = (density j t:ℂ)*(Complex.exp (-z*(t:ℂ))*(-(t:ℂ))) := by
    simp only [integrand, density, pow_succ, ofReal_mul, ofReal_div, ofReal_pow]
    ring
  rw [e]
  exact h

theorem moment_deriv {z : ℂ} (hz : 0 < z.re) (j : ℕ) :
    HasDerivAt (moment j) (-moment (j+1) z) z := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let d := z.re/2
  let S := {w : ℂ | d < w.re}
  have hd : 0 < d := by dsimp [d]; positivity
  have hzS : z ∈ S := by change d < z.re; dsimp [d]; linarith
  have hS : S ∈ 𝓝 z := (isOpen_re_gt d).mem_nhds hzS
  have B : ∀ᵐ t ∂μ, ∀ w ∈ S, ‖-integrand (j+1) w t‖ ≤ (1/12:ℝ)*t^(j+1)*Real.exp (-d*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
    rw [norm_neg]
    exact integrand_bound (show d < w.re from hw).le _ ht
  have D := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) hS
    (Eventually.of_forall fun w => (integrand_measurable j w).aestronglyMeasurable)
    (integrand_integrable hz j) ((integrand_measurable (j+1) z).neg.aestronglyMeasurable)
    B (major_integrable hd (j+1)) (ae_of_all μ fun t w _ => integrand_deriv j w t)).2
  change HasDerivAt (fun w => ∫ t, integrand j w t ∂μ) (-∫ t, integrand (j+1) z t ∂μ) z
  simpa only [integral_neg] using D

theorem moment_ofReal (j : ℕ) (x : ℝ) : moment j (x:ℂ) = (realMoment j x:ℂ) := by
  simp only [moment, realMoment, integrand, ← ofReal_neg, ← ofReal_mul, ← ofReal_exp]
  exact integral_ofReal (𝕜 := ℂ)

theorem realMoment_deriv {x : ℝ} (hx : 0 < x) (j : ℕ) :
    HasDerivAt (realMoment j) (-realMoment (j+1) x) x := by
  have H := (moment_deriv (show 0 < (x:ℂ).re by simpa using hx) j).real_of_complex
  simpa only [moment_ofReal, neg_re, ofReal_re] using H

theorem realMoment_nonneg (j : ℕ) (x : ℝ) : 0 ≤ realMoment j x := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with t ht
  exact mul_nonneg (density_nonneg j ht) (Real.exp_pos _).le

theorem realMoment_zero_bound {x : ℝ} (hx : 0 < x) : realMoment 0 x ≤ 1/(12*x) := by
  have bound : realMoment 0 x ≤
      ∫ t : ℝ in Ioi (0:ℝ), (1/12:ℝ)*t^0*Real.exp (-x*t) := by
    apply integral_mono_ae (real_integrand_integrable hx 0) (major_integrable hx 0)
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with t ht
    exact mul_le_mul_of_nonneg_right (density_bound 0 ht) (Real.exp_pos _).le
  simp_rw [pow_zero, mul_one] at bound
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hx)] at bound
  norm_num at bound
  convert bound using 1
  field_simp

end GLZ.Binet
