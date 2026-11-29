module

public import GLZ.GammaLaplace
public import GLZ.ParametricHolomorphic
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! A weighted Gamma integral can be rescaled by a complex parameter as
long as its real part dominates the exponential growth of the amplitude.
The two sides are holomorphic and coincide on positive real scales. -/

@[expose] public section

namespace GLZ.WeightedLaplace

open Complex MeasureTheory Set Filter Metric
open scoped Topology

noncomputable def integral (f : ℂ → ℂ) (m : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), GammaLaplace.kernel m z t*f (t:ℂ)

noncomputable def scaled (f : ℂ → ℂ) (m : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), GammaLaplace.kernel m 1 t*f ((t:ℂ)/z)

private theorem lower_ball {z : ℂ} {r : ℝ} :
    ∀ w ∈ ball z (2*((z.re-r)/4)), (z.re+r)/2 < w.re := by
  intro w hw
  have h := mem_ball.mp hw
  rw [dist_eq_norm] at h
  have k := (abs_le.mp (abs_re_le_norm (w-z))).1
  rw [sub_re] at k
  linarith

private theorem kernel_aemeas (m : ℝ) (z : ℂ) :
    AEStronglyMeasurable (GammaLaplace.kernel m z) (volume.restrict (Ioi (0:ℝ))) :=
  (GammaLaplace.kernel_measurable m z).aestronglyMeasurable

private theorem integral_differentiableAt {f : ℂ → ℂ} {m r C : ℝ}
    (hm : 0 < m) (hd : DifferentiableOn ℂ f {w | 0 < w.re})
    (hf : ∀ w : ℂ, 0 < w.re → ‖f w‖ ≤ C*Real.exp (r*‖w‖))
    {z : ℂ} (hz : r < z.re) : DifferentiableAt ℂ (integral f m) z := by
  let δ := (z.re-r)/4
  let d := (z.re+r)/2
  let μ := volume.restrict (Ioi (0:ℝ))
  have δp : 0 < δ := by dsimp [δ]; linarith
  have dr : 0 < d-r := by dsimp [d]; linarith
  have ae : ∀ᵐ t ∂μ, t ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  have measF : AEStronglyMeasurable (fun t : ℝ => f (t:ℂ)) μ :=
    (hd.continuousOn.comp continuous_ofReal.continuousOn (fun t ht => by simpa using ht)).aestronglyMeasurable
      measurableSet_Ioi
  have int := (GammaLaplace.gamma_majorant hm dr).const_mul C
  change DifferentiableAt ℂ (fun w => ∫ t, GammaLaplace.kernel m w t*f (t:ℂ) ∂μ) z
  apply differentiableAt_integral_of_dominated_holomorphic δp
    (B := fun t => C*(t^(m-1)*Real.exp (-(d-r)*t)))
  · intro w _
    exact (kernel_aemeas m w).mul measF
  · exact ae_of_all _ fun t => by
      unfold GammaLaplace.kernel
      fun_prop
  · filter_upwards [ae] with t ht w hw
    have tp : 0 < t := ht
    have wp : d < w.re := lower_ball w hw
    have B := hf (t:ℂ) (by simpa using tp)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos tp] at B
    rw [norm_mul, GammaLaplace.norm_kernel m w tp]
    calc
      _ ≤ (t^(m-1)*Real.exp (-d*t))*(C*Real.exp (r*t)) := by
        apply mul_le_mul _ B (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg wp.le) tp.le)) (by positivity)
      _ = _ := by
        rw [show -(d-r)*t = -d*t+r*t by ring, Real.exp_add]
        ring
  · exact int

private theorem scaled_differentiableAt {f : ℂ → ℂ} {m r C : ℝ}
    (hm : 0 < m) (hr : 0 ≤ r) (hC : 0 ≤ C) (hd : DifferentiableOn ℂ f {w | 0 < w.re})
    (hf : ∀ w : ℂ, 0 < w.re → ‖f w‖ ≤ C*Real.exp (r*‖w‖))
    {z : ℂ} (hz : r < z.re) : DifferentiableAt ℂ (scaled f m) z := by
  let δ := (z.re-r)/4
  let d := (z.re+r)/2
  let U := ball z (2*δ)
  let μ := volume.restrict (Ioi (0:ℝ))
  have δp : 0 < δ := by dsimp [δ]; linarith
  have dr : r < d := by dsimp [d]; linarith
  have dp : 0 < d := hr.trans_lt dr
  have κ : 0 < 1-r/d := sub_pos.mpr ((div_lt_one dp).mpr dr)
  have ae : ∀ᵐ t ∂μ, t ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  have pos (w : ℂ) (hw : w ∈ U) {t : ℝ} (ht : 0 < t) : 0 < ((t:ℂ)/w).re := by
    have wp : 0 < w.re := dp.trans (lower_ball w hw)
    have wn : w ≠ 0 := fun e => wp.ne' (by rw [e, zero_re])
    rw [div_eq_mul_inv, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, inv_re]
    exact mul_pos ht (div_pos wp (normSq_pos.mpr wn))
  change DifferentiableAt ℂ (fun w => ∫ t, GammaLaplace.kernel m 1 t*f ((t:ℂ)/w) ∂μ) z
  apply differentiableAt_integral_of_dominated_holomorphic δp
    (B := fun t => C*(t^(m-1)*Real.exp (-(1-r/d)*t)))
  · intro w (hw : w ∈ U)
    have ct : ContinuousOn (fun t : ℝ => f ((t:ℂ)/w)) (Ioi 0) :=
      hd.continuousOn.comp ((continuous_ofReal.div_const w).continuousOn)
        (fun t ht => pos w hw ht)
    exact (kernel_aemeas m 1).mul (ct.aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae] with t ht
    intro w (hw : w ∈ U)
    have wpos := dp.trans (lower_ball w hw)
    have wn : w ≠ 0 := fun e => wpos.ne' (by rw [e, zero_re])
    have p : (t:ℂ)/w ∈ ({u : ℂ | 0 < u.re} : Set ℂ) := pos w hw ht
    have h := (hd.differentiableAt ((isOpen_re_gt 0).mem_nhds p)).comp w
      (show DifferentiableAt ℂ (fun w : ℂ => (t:ℂ)/w) w by fun_prop (disch := exact wn))
    exact (h.const_mul (GammaLaplace.kernel m 1 t)).differentiableWithinAt
  · filter_upwards [ae] with t ht w (hw : w ∈ U)
    have tp : 0 < t := ht
    have wNorm : d ≤ ‖w‖ := (lower_ball w hw).le.trans (re_le_norm w)
    have normDiv : ‖(t:ℂ)/w‖ ≤ t/d := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos tp]
      exact div_le_div_of_nonneg_left tp.le dp wNorm
    rw [norm_mul, GammaLaplace.norm_kernel m 1 tp, one_re, neg_one_mul]
    calc
      _ ≤ (t^(m-1)*Real.exp (-t))*(C*Real.exp (r*(t/d))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (hf _ (pos w hw tp)).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left normDiv hr)) hC)
      _ = _ := by
        rw [show -(1-r/d)*t = -t+r*(t/d) by ring, Real.exp_add]
        ring
  · exact (GammaLaplace.gamma_majorant hm κ).const_mul C

private theorem scale_real (f : ℂ → ℂ) (m : ℝ) {t : ℝ} (ht : 0 < t) :
    integral f m (t:ℂ) = ((t:ℂ)⁻¹)^((m:ℂ))*scaled f m (t:ℂ) := by
  let p := (m:ℂ)-1
  let K (x : ℝ) := ((t:ℂ)⁻¹)^p*(GammaLaplace.kernel m 1 x*f ((x:ℂ)/(t:ℂ)))
  have tn : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have e (x : ℝ) (hx : 0 < x) : GammaLaplace.kernel m (t:ℂ) x*f (x:ℂ) = K (t*x) := by
    have pp : ((t:ℂ)⁻¹)^p*((t*x:ℝ):ℂ)^p = (x:ℂ)^p := by
      rw [← ofReal_inv, ← mul_cpow_ofReal_nonneg (inv_pos.mpr ht).le (mul_pos ht hx).le,
        ← ofReal_mul, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    have eDiv : (((t*x:ℝ):ℂ)/(t:ℂ)) = (x:ℂ) := by
      rw [ofReal_mul, mul_comm (t:ℂ) (x:ℂ), mul_div_cancel_right₀ _ tn]
    have eExp : -((t*x:ℝ):ℂ) = -(t:ℂ)*(x:ℂ) := by
      push_cast
      ring
    simp only [GammaLaplace.kernel, K, eDiv, neg_one_mul, eExp]
    change (x:ℂ)^p*Complex.exp (-(t:ℂ)*(x:ℂ))*f (x:ℂ) = _
    rw [← pp]
    ring
  unfold integral
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => e x hx),
    integral_comp_mul_left_Ioi K 0 ht, mul_zero, real_smul]
  change (t⁻¹:ℝ)*(∫ x in Ioi (0:ℝ), K x) = _
  unfold K
  rw [integral_const_mul, ← mul_assoc]
  have Q : (t⁻¹:ℝ)*((t:ℂ)⁻¹)^p = ((t:ℂ)⁻¹)^((m:ℂ)) := by
    rw [ofReal_inv]
    nth_rewrite 1 [← cpow_one ((t:ℂ)⁻¹)]
    rw [← cpow_add _ _ (inv_ne_zero tn), show 1+p = (m:ℂ) by dsimp [p]; ring]
  rw [Q]
  rfl

/-- Scaling the amplitude inside a Gamma integral by a complex number
does not require a separate contour deformation. -/
theorem integral_eq_scaled {f : ℂ → ℂ} {m r C : ℝ} (hm : 0 < m) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hd : DifferentiableOn ℂ f {w | 0 < w.re})
    (hf : ∀ w : ℂ, 0 < w.re → ‖f w‖ ≤ C*Real.exp (r*‖w‖))
    {z : ℂ} (hz : r < z.re) :
    integral f m z = z⁻¹^((m:ℂ))*scaled f m z := by
  let U := {w : ℂ | r < w.re}
  let g (w : ℂ) := w⁻¹^((m:ℂ))*scaled f m w
  have openU : IsOpen U := isOpen_re_gt r
  have fa : AnalyticOnNhd ℂ (integral f m) U := by
    apply DifferentiableOn.analyticOnNhd _ openU
    exact fun _ hw => (integral_differentiableAt hm hd hf hw).differentiableWithinAt
  have ga : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ openU
    intro w hw
    have wp : 0 < w.re := hr.trans_lt hw
    have wn : w ≠ 0 := fun e => wp.ne' (by rw [e, zero_re])
    have sw : w⁻¹ ∈ slitPlane := Or.inl (by rw [inv_re]; exact div_pos wp (normSq_pos.mpr wn))
    have f₀ : DifferentiableAt ℂ (fun w : ℂ => w⁻¹^((m:ℂ))) w := by
      fun_prop (disch := assumption)
    exact (f₀.mul (scaled_differentiableAt hm hr hC hd hf hw)).differentiableWithinAt
  let base := r+1
  have bU : (base:ℂ) ∈ U := by dsimp [base,U]; simp
  have lim : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] base) (𝓝[≠] (base:ℂ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · have h : ({base}ᶜ : Set ℝ) ∈ 𝓝[≠] base := self_mem_nhdsWithin
      filter_upwards [h] with t ht
      simpa using ht
  have rb : r < base := by dsimp [base]; linarith
  have hNear : ∀ᶠ t : ℝ in 𝓝[≠] base, r < t :=
    (eventually_gt_nhds rb).filter_mono nhdsWithin_le_nhds
  have eqNear : ∃ᶠ w in 𝓝[≠] (base:ℂ), integral f m w = g w :=
    lim.frequently ((hNear.mono fun t ht => scale_real f m (hr.trans_lt ht)).frequently)
  exact fa.eqOn_of_preconnected_of_frequently_eq ga (convex_halfSpace_re_gt r).isPreconnected bU eqNear hz

/-- The rescaled integral's absolute bound depends on the norm of the
complex scale. This provides summability on the odd frequency lattice. -/
theorem scaled_norm_le {f : ℂ → ℂ} {m r C : ℝ} (hm : 0 < m) (hr : 0 ≤ r)
    (hf : ∀ w : ℂ, 0 < w.re → ‖f w‖ ≤ C*Real.exp (r*‖w‖))
    {z : ℂ} (hz : 0 < z.re) (hrz : r < ‖z‖) :
    ‖scaled f m z‖ ≤ C*(1-r/‖z‖)⁻¹^m*Real.Gamma m := by
  let d := 1-r/‖z‖
  have zp : 0 < ‖z‖ := hr.trans_lt hrz
  have dp : 0 < d := sub_pos.mpr ((div_lt_one zp).mpr hrz)
  have zn : z ≠ 0 := norm_pos_iff.mp zp
  have h : ‖scaled f m z‖ ≤
      ∫ t : ℝ in Ioi (0:ℝ), C*(t^(m-1)*Real.exp (-d*t)) := by
    unfold scaled
    apply norm_integral_le_of_norm_le ((GammaLaplace.gamma_majorant hm dp).const_mul C)
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with t ht
    have tp : 0 < t := ht
    have p : 0 < ((t:ℂ)/z).re := by
      rw [div_eq_mul_inv, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, inv_re]
      exact mul_pos tp (div_pos hz (normSq_pos.mpr zn))
    have nt : ‖(t:ℂ)/z‖ = t/‖z‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos tp]
    have B := hf _ p
    rw [nt] at B
    rw [norm_mul, GammaLaplace.norm_kernel _ _ tp, one_re, neg_one_mul]
    calc
      _ ≤ (t^(m-1)*Real.exp (-t))*(C*Real.exp (r*(t/‖z‖))) :=
        mul_le_mul_of_nonneg_left B (by positivity)
      _ = _ := by
        rw [show -d*t = -t+r*(t/‖z‖) by dsimp [d]; ring, Real.exp_add]
        ring
  rw [integral_const_mul] at h
  simp_rw [neg_mul] at h
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hm dp, one_div] at h
  simpa only [d, mul_assoc] using h

end GLZ.WeightedLaplace
