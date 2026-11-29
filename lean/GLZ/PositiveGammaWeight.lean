module

public import GLZ.BinetBound
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The positive-axis Gamma weight has a logarithmic slope between zero
and one half. The proof uses the real Binet kernel after a scale change. -/

@[expose] public section

namespace GLZ.PositivePhase

open GLZ.Binet MeasureTheory Set

noncomputable def logGammaWeight (a g t : ℝ) : ℝ :=
  realMoment 0 (a*t)-realMoment 0 (g*t)

noncomputable def gammaWeight (a g t : ℝ) : ℝ :=
  Real.exp (logGammaWeight a g t)

private theorem scaled_moment_one {x : ℝ} (hx : 0 < x) :
    x*realMoment 1 x = ∫ s in Ioi (0:ℝ), kernel (s/x)*Real.exp (-s) := by
  let f (s : ℝ) := kernel (s/x)*Real.exp (-s)
  have h := integral_comp_mul_left_Ioi' f (0:ℝ) hx
  simp only [mul_zero, smul_eq_mul] at h
  rw [realMoment, ← h]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have p : 0 < t := ht
  dsimp only [f]
  rw [mul_div_cancel_left₀ t hx.ne', density,pow_one,div_mul_cancel₀ _ p.ne',neg_mul]

private theorem scaled_moment_one_integrable {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s => kernel (s/x)*Real.exp (-s)) (Ioi 0) := by
  have e : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ioi 0) := by
    simpa only [neg_one_mul] using (integrableOn_exp_mul_Ioi (a := (-1:ℝ)) (by norm_num) 0)
  apply (e.const_mul (1/2:ℝ)).mono'
  · unfold kernel GLZ.Binet.auxKernel
    exact (by fun_prop : Measurable fun s : ℝ => _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))]
        with s (hs : 0 < s)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (kernel_nonneg (div_pos hs hx)) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (kernel_le_half (div_pos hs hx)) (Real.exp_pos _).le

private theorem scaled_moment_one_antitone : AntitoneOn (fun x => x*realMoment 1 x) (Ioi 0) := by
  intro x hx y hy hxy
  change y*realMoment 1 y ≤ x*realMoment 1 x
  rw [scaled_moment_one hx,scaled_moment_one hy]
  apply integral_mono_ae (scaled_moment_one_integrable hy) (scaled_moment_one_integrable hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0:ℝ))]
      with s (hs : 0 < s)
  exact mul_le_mul_of_nonneg_right
    (kernel_monotone (div_pos hs hy) (div_pos hs hx) (div_le_div_of_nonneg_left hs.le hx hxy))
    (Real.exp_pos _).le

private theorem scaled_moment_one_bounds {x : ℝ} (hx : 0 < x) :
    0 ≤ x*realMoment 1 x ∧ x*realMoment 1 x ≤ 1/2 := by
  refine ⟨mul_nonneg hx.le (realMoment_nonneg 1 x),?_⟩
  have b := norm_mul_moment_one (z := (x:ℂ)) (by simpa only [Complex.ofReal_re])
  rw [moment_ofReal, ← Complex.ofReal_mul, Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hx.le (realMoment_nonneg 1 x))] at b
  exact b

private theorem logGammaWeight_deriv {a g t : ℝ} (ha : 0 < a) (hg : 0 < g) (ht : 0 < t) :
    HasDerivAt (logGammaWeight a g) (g*realMoment 1 (g*t)-a*realMoment 1 (a*t)) t := by
  have p := (realMoment_deriv (mul_pos ha ht) 0).comp t ((hasDerivAt_id t).const_mul a)
  have q := (realMoment_deriv (mul_pos hg ht) 0).comp t ((hasDerivAt_id t).const_mul g)
  unfold logGammaWeight
  convert p.sub q using 1
  · funext x
    rfl
  · simp only [Nat.zero_add,mul_one]
    ring

/-- The normalized weight increases sublinearly in the logarithmic scale. -/
theorem logGammaWeight_slope {a g t : ℝ} (hg : 0 < g) (ha : g ≤ a) (ht : 0 < t) :
    let d := deriv (logGammaWeight a g) t
    0 ≤ t*d ∧ t*d ≤ 1/2 := by
  have ap := hg.trans_le ha
  change 0 ≤ t*deriv (logGammaWeight a g) t ∧ t*deriv (logGammaWeight a g) t ≤ 1/2
  rw [(logGammaWeight_deriv ap hg ht).deriv]
  have e : t*(g*realMoment 1 (g*t)-a*realMoment 1 (a*t)) =
      (g*t)*realMoment 1 (g*t)-(a*t)*realMoment 1 (a*t) := by ring
  rw [e]
  have h := scaled_moment_one_antitone
    (show 0 < g*t from mul_pos hg ht) (show 0 < a*t from mul_pos ap ht)
    (mul_le_mul_of_nonneg_right ha ht.le)
  exact ⟨sub_nonneg.mpr h, (sub_le_self _ (scaled_moment_one_bounds (mul_pos ap ht)).1).trans
    (scaled_moment_one_bounds (mul_pos hg ht)).2⟩

/-- Comparison of the values at two positive scales. This also describes
exactly the powers needed for Gamma averaging of the Airy approximation. -/
theorem gammaWeight_ratio_bounds {a g t U : ℝ} (hg : 0 < g) (ha : g ≤ a)
    (ht : 0 < t) (hU : 0 < U) :
    min 1 (Real.sqrt U) ≤ gammaWeight a g (t*U)/gammaWeight a g t ∧
      gammaWeight a g (t*U)/gammaWeight a g t ≤ max 1 (Real.sqrt U) := by
  have ap := hg.trans_le ha
  let L := logGammaWeight a g
  let F (v : ℝ) := (Real.log v)/2-L v
  have dL (v : ℝ) (hv : 0 < v) : DifferentiableAt ℝ L v :=
    (logGammaWeight_deriv ap hg hv).differentiableAt
  have dF (v : ℝ) (hv : 0 < v) :
      HasDerivAt F ((1/2)/v-deriv L v) v := by
    have h := ((Real.hasDerivAt_log hv.ne').div_const 2).sub (dL v hv).hasDerivAt
    convert h using 1
    ring
  have monotoneL : MonotoneOn L (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun v hv => (dL v hv).continuousAt.continuousWithinAt)
      (fun v hv => (dL v (interior_subset hv)).differentiableWithinAt)
    intro v hv
    have vp : 0 < v := interior_subset hv
    exact nonneg_of_mul_nonneg_right (logGammaWeight_slope hg ha vp).1 vp
  have monotoneF : MonotoneOn F (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun v hv => (dF v hv).continuousAt.continuousWithinAt)
      (fun v hv => (dF v (interior_subset hv)).differentiableAt.differentiableWithinAt)
    intro v hv
    have vp : 0 < v := interior_subset hv
    rw [(dF v vp).deriv,sub_nonneg,le_div_iff₀ vp]
    simpa only [L,mul_comm] using (logGammaWeight_slope hg ha vp).2
  have tp : 0 < t*U := mul_pos ht hU
  have eq : Real.log (t*U) = Real.log t+Real.log U := Real.log_mul ht.ne' hU.ne'
  have sq : Real.exp (Real.log U/2) = Real.sqrt U := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hU]
    congr 1
    ring
  change min 1 (Real.sqrt U) ≤ Real.exp (L (t*U))/Real.exp (L t) ∧
    Real.exp (L (t*U))/Real.exp (L t) ≤ max 1 (Real.sqrt U)
  rw [← Real.exp_sub, ← sq, ← Real.exp_zero]
  rcases le_total 1 U with up | down
  · have p : t ≤ t*U := by simpa only [mul_one] using mul_le_mul_of_nonneg_left up ht.le
    have e := monotoneL ht tp p
    have f := monotoneF ht tp p
    dsimp only [F] at f
    rw [eq] at f
    have q : 0 ≤ Real.log U/2 := by linarith [Real.log_nonneg up]
    rw [min_eq_left (Real.exp_le_exp.mpr q),max_eq_right (Real.exp_le_exp.mpr q)]
    exact ⟨Real.exp_le_exp.mpr (by linarith),Real.exp_le_exp.mpr (by linarith)⟩
  · have p : t*U ≤ t := by simpa only [mul_one] using mul_le_mul_of_nonneg_left down ht.le
    have e := monotoneL tp ht p
    have f := monotoneF tp ht p
    dsimp only [F] at f
    rw [eq] at f
    have q : Real.log U/2 ≤ 0 := by linarith [Real.log_nonpos hU.le down]
    rw [min_eq_right (Real.exp_le_exp.mpr q),max_eq_left (Real.exp_le_exp.mpr q)]
    exact ⟨Real.exp_le_exp.mpr (by linarith),Real.exp_le_exp.mpr (by linarith)⟩

end GLZ.PositivePhase
