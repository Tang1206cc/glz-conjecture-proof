module

public import GLZ.AiryEnergy
import Mathlib.Analysis.Calculus.Taylor

/-! A quadratic Taylor bound on the oscillatory half-axis, uniform
between any two nonnegative coordinates. -/

@[expose] public section

namespace GLZ.AirySeries

open Set

private theorem airyValue_contDiff_two : ContDiff ℝ 2 airyValue := by
  have d : Differentiable ℝ airyValue := fun x => (airyValue_deriv x).differentiableAt
  have d' : Differentiable ℝ (deriv airyValue) := fun x => (airyValue_ode x).differentiableAt
  have e : deriv (deriv airyValue) = fun x => -(x*airyValue x) := by
    funext x
    exact (airyValue_ode x).deriv
  have c : Continuous (deriv (deriv airyValue)) := by
    rw [e]
    exact (continuous_id.mul d.continuous).neg
  change ContDiff ℝ (1+1) airyValue
  rw [contDiff_succ_iff_deriv]
  exact ⟨d,by simp,(contDiff_one_iff_deriv.mpr ⟨d',c⟩)⟩

theorem airyValue_taylor_error {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |airyValue y-airyValue x-deriv airyValue x*(y-x)| ≤
      (3/10)*max x y*(y-x)^2 := by
  rcases eq_or_ne x y with rfl | e
  · simp
  have D := airyValue_contDiff_two
  have D₁ : ContDiff ℝ 1 airyValue := D.of_le (by norm_num)
  obtain ⟨z,hz,T⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := airyValue) (n := 1) e D.contDiffOn
  have P : taylorWithinEval airyValue 1 (uIcc x y) x y =
      airyValue x+deriv airyValue x*(y-x) := by
    rw [show (1:ℕ) = 0+1 by decide,taylorWithinEval_succ,taylor_within_zero_eval]
    simp only [Nat.zero_add]
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc e) D₁.contDiffAt
      left_mem_uIcc,iteratedDeriv_one]
    norm_num [smul_eq_mul]
    ring
  rw [P,iteratedDeriv_succ,iteratedDeriv_one,(airyValue_ode z).deriv] at T
  have p : 0 ≤ z := (le_min hx hy).trans hz.1.le
  have H : |-(z*airyValue z)| ≤ (3/5)*max x y := by
    rw [abs_neg,abs_mul,abs_of_nonneg p,mul_comm (3/5:ℝ)]
    exact mul_le_mul hz.2.le (airyValue_abs_lt p).le (abs_nonneg _) (hx.trans (le_max_left _ _))
  rw [show airyValue y-airyValue x-deriv airyValue x*(y-x) =
      airyValue y-(airyValue x+deriv airyValue x*(y-x)) by ring,T]
  norm_num [Nat.factorial,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (y-x))] at H ⊢
  nlinarith only [mul_le_mul_of_nonneg_right H (sq_nonneg (y-x))]

end GLZ.AirySeries
