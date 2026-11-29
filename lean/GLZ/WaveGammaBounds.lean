module

public import GLZ.WaveNormalized
public import GLZ.BinetBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Bounds for the Binet correction in the two residue waves. The global
bound compares to the real axis along a circle, while the local bound
is sharper away from zero. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex GLZ.Binet Set MeasureTheory

private theorem moment_difference_on_circle {z : ℂ} (hz : 0 < z.re) :
    ‖moment 0 z-moment 0 (‖z‖:ℂ)‖ ≤ Real.pi/4 := by
  let R := ‖z‖
  let arc (u : ℝ) : ℂ := (R:ℂ)*Complex.exp ((u:ℂ)*I)
  let F (u : ℝ) := moment 0 (arc u)
  let U := Ioo (-(Real.pi/2)) (Real.pi/2)
  have rp : 0 < R := norm_pos_iff.mpr (fun h => hz.ne' (by rw [h, zero_re]))
  have hp (u : ℝ) (hu : u ∈ U) : 0 < (arc u).re := by
    have c := Real.cos_pos_of_mem_Ioo (show u ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from hu)
    have ep : (Complex.exp ((u:ℂ)*I)).re = Real.cos u := by
      rw [Complex.exp_re]
      simp [Complex.mul_re, Complex.mul_im]
    have e : (arc u).re = R*Real.cos u := by
      simp only [arc, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, ep]
    rw [e]
    exact mul_pos rp c
  have hArc (u : ℝ) : HasDerivAt arc (I*arc u) u := by
    have h : HasDerivAt arc _ u := ((ofRealCLM.hasDerivAt.mul_const I).cexp.const_mul (R:ℂ))
    convert h using 1
    simp only [ofRealCLM_apply, ofReal_one, one_mul, arc]
    ring
  have hF (u : ℝ) (hu : u ∈ U) :
      HasDerivAt F (-moment 1 (arc u)*(I*arc u)) u := by
    have hC : HasFDerivAt (moment 0) ((-moment 1 (arc u)) • (1:ℂ →L[ℝ] ℂ)) (arc u) :=
      (moment_deriv (hp u hu) 0).complexToReal_fderiv
    have h := HasFDerivAt.comp_hasDerivAt u hC (hArc u)
    have e : ((-moment 1 (arc u)) • (1:ℂ →L[ℝ] ℂ)) (I*arc u) = -moment 1 (arc u)*(I*arc u) := by
      simp
    rw [e] at h
    exact h
  have hb (u : ℝ) (hu : u ∈ U) :
      ‖-moment 1 (arc u)*(I*arc u)‖ ≤ 1/2 := by
    simpa only [norm_mul, norm_neg, norm_I, one_mul, mul_one, mul_comm] using norm_mul_moment_one (hp u hu)
  have hθ : |arg z| < Real.pi/2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have argU : arg z ∈ U := abs_lt.mp hθ
  have zeroU : (0:ℝ) ∈ U := ⟨by linarith [Real.pi_pos], by positivity⟩
  have h := (convex_Ioo (-(Real.pi/2)) (Real.pi/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hF u hu).hasDerivWithinAt) hb zeroU argU
  have Az : arc (arg z) = z := norm_mul_exp_arg_mul_I z
  have A₀ : arc 0 = (‖z‖:ℂ) := by simp [arc,R]
  simp only [F, Az, A₀, sub_zero, Real.norm_eq_abs] at h
  linarith

private theorem realMoment_antitone : AntitoneOn (realMoment 0) (Ioi 0) := by
  intro x hx y hy hxy
  apply integral_mono_ae (real_integrand_integrable hy 0) (real_integrand_integrable hx 0)
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))] with t ht
  have tp : 0 < t := ht
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hxy) tp.le))
  simpa only [density, pow_zero, mul_one] using
    (div_nonneg (kernel_nonneg tp) tp.le)

private theorem realMoment_logVariation {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    realMoment 0 (b*t)-realMoment 0 t ≤ max 0 (-(Real.log b)/2) := by
  by_cases h : 1 ≤ b
  · have H := realMoment_antitone ht (mul_pos hb ht) (le_mul_of_one_le_left ht.le h)
    exact (sub_nonpos.mpr H).trans (le_max_left _ _)
  have hl : Real.log b ≤ 0 := Real.log_nonpos hb.le (le_of_lt (lt_of_not_ge h))
  rw [max_eq_right (by linarith : 0 ≤ -Real.log b/2)]
  let f (x : ℝ) := realMoment 0 (Real.exp x*t)
  let f' (x : ℝ) := -(realMoment 1 (Real.exp x*t))*(Real.exp x*t)
  have D (u : ℝ) : HasDerivAt f (f' u) u := by
    have P : 0 < Real.exp u*t := mul_pos (Real.exp_pos _) ht
    have H : HasDerivAt (realMoment 0) (-realMoment 1 (Real.exp u*t)) (Real.exp u*t) :=
      realMoment_deriv P 0
    exact H.comp u ((Real.hasDerivAt_exp u).mul_const t)
  have B (u : ℝ) : ‖f' u‖ ≤ 1/2 := by
    let q := Real.exp u*t
    have p : 0 < q := mul_pos (Real.exp_pos _) ht
    have H := norm_mul_moment_one (show 0 < (q:ℂ).re by simpa using p)
    rw [moment_ofReal, ← ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at H
    change ‖-realMoment 1 q*q‖ ≤ _
    simpa only [Real.norm_eq_abs, neg_mul, mul_neg, abs_neg, mul_comm] using H
  have E := (convex_Icc (Real.log b) 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (D u).hasDerivWithinAt) (fun u _ => B u)
    (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl)
  have e : ‖f 0-f (Real.log b)‖ = |realMoment 0 (b*t)-realMoment 0 t| := by
    simp only [f, Real.exp_zero, one_mul, Real.exp_log hb, Real.norm_eq_abs, abs_sub_comm]
  rw [e, zero_sub, Real.norm_eq_abs, abs_neg, abs_of_nonpos hl] at E
  exact (le_abs_self _).trans (by linarith)

private theorem logAmplitude_real_le {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    (logAmplitude b (t:ℂ)).re ≤ max 0 (-(Real.log b)/2) := by
  have V := realMoment_logVariation hb ht
  have N := realMoment_nonneg 0 ((b+1)*t)
  unfold logAmplitude
  rw [← ofReal_mul, ← ofReal_one, ← ofReal_add, ← ofReal_mul]
  simp only [moment_ofReal, sub_re, ofReal_re]
  linarith

private theorem norm_ofReal_mul_eq {b : ℝ} (hb : 0 ≤ b) (z : ℂ) :
    ‖(b:ℂ)*z‖ = b*‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]

/-- Uniform bound for the real part of the logarithmic correction.
It also covers the slow wave when its parameter tends to zero. -/
theorem logAmplitude_re_le {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    (logAmplitude b z).re ≤ 3*Real.pi/4+max 0 (-(Real.log b)/2) := by
  have ha : 0 < ((b:ℂ)*z).re := by
    simpa only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using mul_pos hb hz
  have hb' : 0 < (((b:ℂ)+1)*z).re := by
    have h := mul_pos (show 0 < b+1 by positivity) hz
    simpa only [mul_re, add_re, ofReal_re, one_re, add_im, ofReal_im, one_im, add_zero,
      zero_mul, sub_zero] using h
  have n₀ := moment_difference_on_circle ha
  have n₁ := moment_difference_on_circle hz
  have n₂ := moment_difference_on_circle hb'
  have pn : 0 < ‖z‖ := norm_pos_iff.mpr (fun h => hz.ne' (by rw [h, zero_re]))
  have norm₂ : ‖((b:ℂ)+1)*z‖ = (b+1)*‖z‖ := by
    rw [← ofReal_one, ← ofReal_add]
    exact norm_ofReal_mul_eq (by positivity) _
  rw [norm_ofReal_mul_eq hb.le, ofReal_mul] at n₀
  rw [norm₂, ofReal_mul, ofReal_add, ofReal_one] at n₂
  have E : logAmplitude b z-logAmplitude b (‖z‖:ℂ) =
      ((moment 0 ((b:ℂ)*z)-moment 0 ((b:ℂ)*(‖z‖:ℂ)))-
        (moment 0 z-moment 0 (‖z‖:ℂ)))-
      (moment 0 (((b:ℂ)+1)*z)-moment 0 (((b:ℂ)+1)*(‖z‖:ℂ))) := by
    unfold logAmplitude
    ring
  have B : ‖logAmplitude b z-logAmplitude b (‖z‖:ℂ)‖ ≤ 3*Real.pi/4 := by
    rw [E]
    let u := moment 0 ((b:ℂ)*z)-moment 0 ((b:ℂ)*(‖z‖:ℂ))
    let v := moment 0 z-moment 0 (‖z‖:ℂ)
    let w := moment 0 (((b:ℂ)+1)*z)-moment 0 (((b:ℂ)+1)*(‖z‖:ℂ))
    change ‖u-v-w‖ ≤ _
    have h₀ : ‖u‖ ≤ Real.pi/4 := n₀
    have h₁ : ‖v‖ ≤ Real.pi/4 := n₁
    have h₂ : ‖w‖ ≤ Real.pi/4 := n₂
    linarith [norm_sub_le (u-v) w, norm_sub_le u v]
  have d := (le_abs_self (logAmplitude b z-logAmplitude b (‖z‖:ℂ)).re).trans
    ((abs_re_le_norm _).trans B)
  rw [sub_re] at d
  linarith [logAmplitude_real_le hb pn]

private theorem moment_norm_scale {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    ‖moment 0 ((b:ℂ)*z)‖ ≤ (1/6:ℝ)/(b*‖z‖) := by
  have h : 0 < ((b:ℂ)*z).re := by
    simpa only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using mul_pos hb hz
  have H := norm_mul_moment_zero h
  rw [norm_mul, norm_ofReal_mul_eq hb.le, mul_comm] at H
  have pn : 0 < ‖z‖ := norm_pos_iff.mpr (fun e => hz.ne' (by rw [e, zero_re]))
  exact (le_div_iff₀ (mul_pos hb pn)).mpr H

/-- A smaller large-radius bound uniform for wave parameters at least 1/2. -/
theorem logAmplitude_norm_le {b : ℝ} (hb : 1/2 ≤ b) {z : ℂ} (hz : 0 < z.re) :
    ‖logAmplitude b z‖ ≤ (11/18:ℝ)/‖z‖ := by
  have bp : 0 < b := by linarith
  have Bp : 0 < b+1 := by positivity
  have pn : 0 < ‖z‖ := norm_pos_iff.mpr (fun e => hz.ne' (by rw [e, zero_re]))
  have h₀ := moment_norm_scale bp hz
  have h₁ := moment_norm_scale one_pos hz
  have h₂ := moment_norm_scale Bp hz
  simp only [ofReal_one, one_mul] at h₁
  simp only [ofReal_add, ofReal_one] at h₂
  have p₀ : (1/6:ℝ)/(b*‖z‖) ≤ (1/3:ℝ)/‖z‖ := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ pn.le
    exact (div_le_iff₀ bp).mpr (by linarith)
  have p₂ : (1/6:ℝ)/((b+1)*‖z‖) ≤ (1/9:ℝ)/‖z‖ := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ pn.le
    exact (div_le_iff₀ Bp).mpr (by linarith)
  unfold logAmplitude
  calc
    _ ≤ ‖moment 0 ((b:ℂ)*z)-moment 0 z‖+‖moment 0 (((b:ℂ)+1)*z)‖ := norm_sub_le _ _
    _ ≤ (‖moment 0 ((b:ℂ)*z)‖+‖moment 0 z‖)+‖moment 0 (((b:ℂ)+1)*z)‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ((1/3:ℝ)/‖z‖+(1/6:ℝ)/‖z‖)+(1/9:ℝ)/‖z‖ :=
      add_le_add (add_le_add (h₀.trans p₀) h₁) (h₂.trans p₂)
    _ = _ := by rw [← add_div, ← add_div]; norm_num

end GLZ.WaveNodes
