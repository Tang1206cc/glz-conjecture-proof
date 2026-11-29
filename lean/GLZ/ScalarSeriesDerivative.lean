module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Module.Convex

/-! Scalar power series with geometric coefficient bounds can be
differentiated term by term on any smaller disk. -/

@[expose] public section

namespace GLZ

open Complex Set Filter Metric
open scoped Topology

theorem summable_nat_add_one_mul_geometric {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x < 1) :
    Summable (fun n : ℕ => ((n:ℝ)+1)*x^n) := by
  have h : ‖x‖ < 1 := by simpa only [Real.norm_of_nonneg h₀] using h₁
  have s := (summable_pow_mul_geometric_of_norm_lt_one 1 h).add
    (summable_geometric_of_lt_one h₀ h₁)
  apply s.congr
  intro n
  simp only [pow_one]
  ring

theorem hasDerivAt_scalar_tsum {a : ℕ → ℂ} {C q r : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hr : 0 < r) (hqr : q*r < 1) (A : ∀ n, ‖a n‖ ≤ C*q^n)
    {z : ℂ} (hz : ‖z‖ < r) :
    HasDerivAt (fun w => ∑' n, a n*w^n)
      (∑' n, a (n+1)*((n+1:ℕ):ℂ)*z^n) z := by
  let R := q*r
  let g (n : ℕ) (w : ℂ) := a (n+1)*w^(n+1)
  let D (n : ℕ) (w : ℂ) := a (n+1)*((n+1:ℕ):ℂ)*w^n
  let u (n : ℕ) := (C*q)*((n:ℝ)+1)*R^n
  have Rp : 0 ≤ R := mul_nonneg hq hr.le
  have s₁ := summable_nat_add_one_mul_geometric Rp hqr
  have s₂ : Summable u := by
    have h := s₁.mul_left (C*q)
    exact h.congr (fun n => by unfold u; ring)
  have d (n : ℕ) (w : ℂ) : HasDerivAt (g n) (D n w) w := by
    have h := ((hasDerivAt_id w).pow (n+1)).const_mul (a (n+1))
    simpa only [g,D,Pi.pow_apply,id_eq,Nat.add_sub_cancel,mul_one,mul_assoc] using h
  have bound (n : ℕ) (w : ℂ) (hw : w ∈ ball (0:ℂ) r) : ‖D n w‖ ≤ u n := by
    have W : ‖w‖ ≤ r := by simpa only [dist_zero_right] using (mem_ball.mp hw).le
    unfold D
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]
    have T := mul_le_mul (mul_le_mul_of_nonneg_right (A (n+1)) (by positivity : 0 ≤ (n:ℝ)+1))
      (pow_le_pow_left₀ (norm_nonneg _) W n) (pow_nonneg (norm_nonneg _) _)
      (by positivity : 0 ≤ C*q^(n+1)*((n:ℝ)+1))
    refine T.trans_eq ?_
    unfold u R
    rw [pow_succ,mul_pow]
    ring
  have g0 : Summable (fun n => g n 0) := by
    simp only [g,zero_pow (Nat.succ_ne_zero _),mul_zero]
    exact summable_zero
  have h := hasDerivAt_tsum_of_isPreconnected s₂ isOpen_ball (convex_ball (0:ℂ) r).isPreconnected
    (fun n w _ => d n w) bound (mem_ball_self hr) g0
    (show z ∈ ball (0:ℂ) r by simpa only [mem_ball,dist_zero_right] using hz)
  have near : ∀ᶠ w in 𝓝 z, w ∈ ball (0:ℂ) r :=
    isOpen_ball.mem_nhds (by simpa only [mem_ball,dist_zero_right] using hz)
  apply (h.const_add (a 0)).congr_of_eventuallyEq
  filter_upwards [near] with w hw
  have W : ‖w‖ < r := by simpa only [dist_zero_right] using mem_ball.mp hw
  have qW : q*‖w‖ < 1 := (mul_le_mul_of_nonneg_left W.le hq).trans_lt hqr
  have Sw : Summable (fun n : ℕ => a n*w^n) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity : 0 ≤ q*‖w‖) qW).mul_left C)
    intro n
    rw [norm_mul,norm_pow,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (A n) (pow_nonneg (norm_nonneg _) _)
  simpa only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,pow_zero,mul_one,g]
    using (Sw.sum_add_tsum_nat_add 1).symm

end GLZ
