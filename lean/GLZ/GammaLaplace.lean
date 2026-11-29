module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The elementary Laplace transform on a complex right half-plane.
This extends the real-scale Gamma integral used in the Fourier model. -/

@[expose] public section

namespace GLZ.GammaLaplace

open Complex MeasureTheory Set Filter
open scoped Topology

noncomputable def kernel (m : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (t:ℂ)^((m:ℂ)-1)*Complex.exp (-z*(t:ℂ))

noncomputable def transform (m : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), kernel m z t

theorem norm_kernel (m : ℝ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖kernel m z t‖ = t^(m-1)*Real.exp (-z.re*t) := by
  have e : (t:ℂ)^((m:ℂ)-1) = ((t^(m-1):ℝ):ℂ) := by
    rw [show (m:ℂ)-1 = ((m-1:ℝ):ℂ) by push_cast; rfl, ← ofReal_cpow ht.le]
  rw [kernel, e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ht.le _), Complex.norm_exp]
  simp [Complex.mul_re]

theorem kernel_measurable (m : ℝ) (z : ℂ) : Measurable (kernel m z) := by
  unfold kernel
  fun_prop

theorem gamma_majorant {m d : ℝ} (hm : 0 < m) (hd : 0 < d) :
    Integrable (fun t : ℝ => t^(m-1)*Real.exp (-d*t)) (volume.restrict (Ioi 0)) := by
  simpa only [Real.rpow_one, IntegrableOn] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := m-1) (p := 1) (b := d)
      (by linarith) (by norm_num) hd)

private theorem transform_differentiableAt {m : ℝ} (hm : 0 < m) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (transform m) z := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let d := z.re/2
  let U := {w : ℂ | d < w.re}
  let K' (w : ℂ) (t : ℝ) := -(t:ℂ)*kernel m w t
  have hd : 0 < d := by dsimp [d]; positivity
  have hzU : z ∈ U := by change d < z.re; dsimp [d]; linarith
  have hU : U ∈ 𝓝 z := (isOpen_re_gt d).mem_nhds hzU
  have tPos : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have bound {w : ℂ} (hw : w ∈ U) {t : ℝ} (ht : 0 < t) :
      ‖kernel m w t‖ ≤ t^(m-1)*Real.exp (-d*t) := by
    rw [norm_kernel m w ht]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.rpow_nonneg ht.le _)
    change d < w.re at hw
    exact mul_le_mul_of_nonneg_right (neg_le_neg hw.le) ht.le
  have derivMeas : AEStronglyMeasurable (K' z) μ := by
    exact ((continuous_ofReal.measurable.neg).mul (kernel_measurable m z)).aestronglyMeasurable
  have derivBound : ∀ᵐ t ∂μ, ∀ w ∈ U, ‖K' w t‖ ≤ t^m*Real.exp (-d*t) := by
    filter_upwards [tPos] with t ht w hw
    have p : t*t^(m-1) = t^m := by
      calc
        _ = t^(1:ℝ)*t^(m-1) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add ht, show (1:ℝ)+(m-1)=m by ring]
    change ‖-(t:ℂ)*kernel m w t‖ ≤ _
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    calc
      _ ≤ t*(t^(m-1)*Real.exp (-d*t)) := mul_le_mul_of_nonneg_left (bound hw ht) ht.le
      _ = _ := by rw [← mul_assoc, p]
  have it : Integrable (fun t : ℝ => t^m*Real.exp (-d*t)) μ := by
    have h := gamma_majorant (m := m+1) (by positivity) hd
    exact (show (m+1)-1=m by ring) ▸ h
  have derivative (w : ℂ) (t : ℝ) : HasDerivAt (fun x => kernel m x t) (K' w t) w := by
    have lin : HasDerivAt (fun x : ℂ => -x*(t:ℂ)) (-(t:ℂ)) w := by
      simpa using ((hasDerivAt_id w).neg.mul_const (t:ℂ))
    have hg := ((Complex.hasDerivAt_exp _).comp w lin).const_mul ((t:ℂ)^((m:ℂ)-1))
    have e : K' w t = (t:ℂ)^((m:ℂ)-1)*(Complex.exp (-w*(t:ℂ))*(-(t:ℂ))) := by
      dsimp only [K', kernel]
      ring
    rw [e]
    exact hg
  have hf := (gamma_majorant hm hd).mono' (kernel_measurable m z).aestronglyMeasurable
    (tPos.mono fun t ht => bound hzU ht)
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) hU
    (Eventually.of_forall fun w => (kernel_measurable m w).aestronglyMeasurable)
    hf derivMeas derivBound it (ae_of_all μ fun t w _ => derivative w t)
  exact H.2.differentiableAt

/-- The Gamma integral with a complex scale of strictly positive real part. -/
theorem transform_eq {m : ℝ} (hm : 0 < m) {z : ℂ} (hz : 0 < z.re) :
    transform m z = z⁻¹^(m:ℂ)*Gamma m := by
  let U := {w : ℂ | 0 < w.re}
  let f := transform m
  let g (w : ℂ) := w⁻¹^(m:ℂ)*Gamma m
  have openU : IsOpen U := isOpen_re_gt 0
  have fd : DifferentiableOn ℂ f U :=
    fun _ hw => (transform_differentiableAt hm hw).differentiableWithinAt
  have fa : AnalyticOnNhd ℂ f U := fd.analyticOnNhd openU
  have ga : AnalyticOnNhd ℂ g U := by
    intro w hw
    have nn : w ≠ 0 := fun eq => (show 0 < w.re from hw).ne' (by rw [eq, zero_re])
    have re : 0 < w⁻¹.re := by
      rw [inv_re]
      exact div_pos hw (normSq_pos.mpr nn)
    have slit : w⁻¹ ∈ slitPlane := Or.inl re
    dsimp only [g]
    fun_prop (disch := assumption)
  have hReal (t : ℝ) (ht : 0 < t) : f t = g t := by
    unfold f transform kernel g
    simpa only [one_div, neg_mul] using
      (integral_cpow_mul_exp_neg_mul_Ioi (a := (m:ℂ)) (r := t)
        (by simpa only [ofReal_re] using hm) ht)
  have lim : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · have h : ({1}ᶜ : Set ℝ) ∈ 𝓝[≠] (1:ℝ) := self_mem_nhdsWithin
      filter_upwards [h] with t ht
      simpa using ht
  have hNear : ∀ᶠ t : ℝ in 𝓝[≠] (1:ℝ), 0 < t :=
    (eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have eqNear : ∃ᶠ w in 𝓝[≠] (1:ℂ), f w = g w :=
    lim.frequently ((hNear.mono hReal).frequently)
  exact fa.eqOn_of_preconnected_of_frequently_eq ga (convex_halfSpace_re_gt 0).isPreconnected
    (show (1:ℂ) ∈ U by simp [U]) eqNear hz

end GLZ.GammaLaplace
