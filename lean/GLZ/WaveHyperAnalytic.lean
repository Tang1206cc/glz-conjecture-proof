module

public import GLZ.WaveHyperBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! The hypergeometric factor is holomorphic even when its order and
argument both vary with the complex wave coordinate. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Set

private theorem wave_gamma_re_pos {b : ℝ} (hb : 0 < b) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    0 < (1+((b:ℂ)+1)*s+n).re := by
  simp only [add_re, mul_re, add_im, ofReal_re, ofReal_im, one_re, one_im,
    zero_mul, add_zero, sub_zero, natCast_re]
  positivity

private theorem gamma_affine_differentiableAt {b : ℝ} (hb : 0 < b) {s : ℂ} (hs : 0 < s.re)
    (n : ℕ) : DifferentiableAt ℂ (fun w : ℂ => Gamma (1+((b:ℂ)+1)*w+n)) s := by
  have hn (k : ℕ) : (1+((b:ℂ)+1)*s+n) ≠ -(k:ℂ) := by
    intro e
    have h := wave_gamma_re_pos hb hs n
    rw [e, neg_re, natCast_re] at h
    exact not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg _)) h
  exact (differentiableAt_Gamma _ hn).comp s (by fun_prop)

private theorem hyperTerm_differentiableAt {b : ℝ} (hb : 0 < b) (r : ℝ)
    {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    DifferentiableAt ℂ (fun w => hyperTerm b r w n) s := by
  have H := gamma_affine_differentiableAt hb hs 0
  simp only [Nat.cast_zero, add_zero] at H
  have G := gamma_affine_differentiableAt hb hs n
  have D : DifferentiableAt ℂ (fun w : ℂ => ((b*r:ℝ)*w^2)^n) s := by fun_prop
  have hZ : (n.factorial:ℂ)*Gamma (1+((b:ℂ)+1)*s+n) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero n)
      (Gamma_ne_zero_of_re_pos (wave_gamma_re_pos hb hs n))
  unfold hyperTerm
  exact H.mul (D.div (G.const_mul _) hZ)

theorem hyperFactor_differentiableAt {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (hyperFactor b r) s := by
  let U := Metric.ball s 1 ∩ {w : ℂ | 0 < w.re}
  have openU : IsOpen U := Metric.isOpen_ball.inter (isOpen_re_gt 0)
  have hsU : s ∈ U := ⟨Metric.mem_ball_self one_pos,hs⟩
  let R := r*(‖s‖+1)
  let u (n : ℕ) := R^n/(n.factorial:ℝ)
  have H : DifferentiableOn ℂ (fun w : ℂ => ∑' n : ℕ, hyperTerm b r w n) U := by
    apply differentiableOn_tsum_of_summable_norm (U := U) (u := u) (Real.summable_pow_div_factorial R)
      (fun n w hw => (hyperTerm_differentiableAt hb r hw.2 n).differentiableWithinAt) openU
    intro n w hw
    have h : ‖w‖ ≤ ‖s‖+1 := by
      have D := (Metric.mem_ball.mp hw.1).le
      rw [dist_eq_norm] at D
      linarith [norm_sub_norm_le w s]
    exact (norm_hyperTerm_le hb hr hw.2 n).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h hr) _) (by positivity))
  have equal : hyperFactor b r = (fun w => ∑' n : ℕ, hyperTerm b r w n) :=
    funext fun w => (hasSum_hyperTerm (b := b) (r := r) w).tsum_eq.symm
  rw [equal]
  exact H.differentiableAt (openU.mem_nhds hsU)

end GLZ.WaveNodes
