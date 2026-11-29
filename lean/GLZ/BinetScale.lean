module

public import GLZ.Binet
public import GLZ.BinetBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Logarithmic changes of scale in Binet's formula. The exact Gamma
ratio extends continuously to either imaginary boundary ray. -/

@[expose] public section

namespace GLZ.Binet

open Complex Filter Set
open scoped Topology

theorem norm_scaled_moment_difference {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : 0 < z.re) :
    ‖moment 0 ((a:ℂ)*z)-moment 0 ((b:ℂ)*z)‖ ≤ |Real.log a-Real.log b|/2 := by
  let w (x : ℝ) := (Real.exp x:ℂ)*z
  let F (x : ℝ) := moment 0 (w x)
  have wp (x : ℝ) : 0 < (w x).re := by
    simpa only [w,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using
      mul_pos (Real.exp_pos x) hz
  have D (x : ℝ) : HasDerivAt F (-(moment 1 (w x)*w x)) x := by
    have d : HasDerivAt w (w x) x := ((Real.hasDerivAt_exp x).ofReal_comp).mul_const z
    simpa only [F,Function.comp_def,Nat.zero_add,neg_mul] using
      (moment_deriv (wp x) 0).comp x d
  have B (x : ℝ) : ‖-(moment 1 (w x)*w x)‖ ≤ 1/2 := by
    rw [norm_neg,mul_comm]
    exact norm_mul_moment_one (wp x)
  have L (x y : ℝ) (h : x ≤ y) : ‖F y-F x‖ ≤ (1/2:ℝ)*(y-x) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ => (D t).hasDerivWithinAt) (fun t _ => B t) y (right_mem_Icc.mpr h)
  have ew {t : ℝ} (ht : 0 < t) : F (Real.log t) = moment 0 ((t:ℂ)*z) := by
    simp only [F,w,Real.exp_log ht]
  rw [← ew ha,← ew hb]
  rcases le_total (Real.log b) (Real.log a) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    convert L _ _ h using 1
    ring
  · rw [norm_sub_rev,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    convert L _ _ h using 1
    ring

noncomputable def scaleExponent (a b : ℝ) (z : ℂ) : ℂ :=
  z*((((a-b:ℝ):ℂ))*(Complex.log z-1)+((a*Real.log a-b*Real.log b:ℝ):ℂ))

/-- Ratio of the two Stirling remainders with the principal logarithm. -/
noncomputable def scaleStirling (a b : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt (b/a):ℂ)*(Gamma (1+(a:ℂ)*z)/Gamma (1+(b:ℂ)*z))*Complex.exp (-scaleExponent a b z)

private theorem sqrt_ratio_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt (b/a):ℂ) = Complex.exp (((Real.log b-Real.log a)/2:ℝ):ℂ) := by
  rw [← ofReal_exp,← Real.log_div hb.ne' ha.ne',Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (div_pos hb ha)]
  congr 2
  ring

theorem scaleStirling_eq_exp_moments {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : 0 < z.re) :
    scaleStirling a b z = Complex.exp (moment 0 ((a:ℂ)*z)-moment 0 ((b:ℂ)*z)) := by
  let F (t : ℝ) := ((t:ℂ)*z+1/2)*Complex.log ((t:ℂ)*z)-(t:ℂ)*z+
    ((Real.log (Real.sqrt Real.pi)+Real.log 2/2:ℝ):ℂ)+moment 0 ((t:ℂ)*z)
  have Z : z ≠ 0 := fun h => hz.ne' (by rw [h,zero_re])
  have g {t : ℝ} (ht : 0 < t) : Gamma (1+(t:ℂ)*z) = Complex.exp (F t) := by
    rw [add_comm 1]
    apply gamma_add_one_binet
    simpa only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using mul_pos ht hz
  rw [scaleStirling,sqrt_ratio_exp ha hb,g ha,g hb,← Complex.exp_sub,
    ← Complex.exp_add,← Complex.exp_add]
  congr 1
  dsimp [F,scaleExponent]
  rw [Complex.log_ofReal_mul ha Z,Complex.log_ofReal_mul hb Z]
  push_cast
  ring

theorem differentiableAt_scaleStirling {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : 0 ≤ z.re) (hn : z ≠ 0) : DifferentiableAt ℂ (scaleStirling a b) z := by
  have hZ : z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    rcases hz.eq_or_lt with he | hp
    · exact Or.inr (fun e => hn (Complex.ext (he.symm.trans zero_re.symm) (e.trans zero_im.symm)))
    · exact Or.inl hp
  have G (t : ℝ) (ht : 0 < t) : 0 < (1+(t:ℂ)*z).re := by
    simp only [add_re,one_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    linarith [mul_nonneg ht.le hz]
  have f (t : ℝ) (ht : 0 < t) :
      DifferentiableAt ℂ (fun w : ℂ => Gamma (1+(t:ℂ)*w)) z := by
    apply (Complex.differentiableAt_Gamma _ ?_).comp z (by fun_prop)
    intro n hn'
    have h := congrArg Complex.re hn'
    simp only [neg_re,natCast_re] at h
    linarith [G t ht,Nat.cast_nonneg (α := ℝ) n]
  have H : DifferentiableAt ℂ (scaleExponent a b) z := by
    unfold scaleExponent
    exact differentiableAt_id.mul (((Complex.differentiableAt_log hZ).sub_const _).const_mul _
      |>.add_const _)
  unfold scaleStirling
  exact (((f a ha).div (f b hb) (Gamma_ne_zero_of_re_pos (G b hb))).const_mul _).mul H.neg.cexp

theorem norm_scaleStirling_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : 0 ≤ z.re) (hn : z ≠ 0) :
    ‖scaleStirling a b z‖ ≤ Real.exp (|Real.log a-Real.log b|/2) := by
  have B {w : ℂ} (hw : 0 < w.re) :
      ‖scaleStirling a b w‖ ≤ Real.exp (|Real.log a-Real.log b|/2) := by
    rw [scaleStirling_eq_exp_moments ha hb hw,norm_exp,Real.exp_le_exp]
    exact (re_le_norm _).trans (norm_scaled_moment_difference ha hb hw)
  let v (n : ℕ) := z+((((n:ℝ)+1)⁻¹:ℝ):ℂ)
  have L₀ : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have L : Tendsto v atTop (𝓝 z) := by
    have h := (continuous_ofReal.tendsto (0:ℝ)).comp L₀
    simpa only [v,Function.comp_def,ofReal_zero,add_zero] using
      ((tendsto_const_nhds (x := z)).add h)
  apply le_of_tendsto ((differentiableAt_scaleStirling ha hb hz hn).continuousAt.norm.tendsto.comp L)
  filter_upwards with n
  apply B
  simp only [v,add_re,ofReal_re]
  exact add_pos_of_nonneg_of_pos hz (inv_pos.mpr (by positivity))

end GLZ.Binet
