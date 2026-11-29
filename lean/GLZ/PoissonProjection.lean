module

public import GLZ.PoissonPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The real projection at an integer phase tolerates the clock error and
the sum of the higher odd frequencies on one common amplitude scale. -/

@[expose] public section

namespace GLZ.PoissonWeights

open Complex

theorem positive_projection {N : ℕ} (hN : 400 ≤ N) {H θ ε : ℝ}
    (hH : H^2 ≤ (81/16)*(N:ℝ)) (hθ : |θ| ≤ 1/250) (hp : 0 < ε)
    (A : ℂ) (B : ℕ → ℂ) (hA : ε/5 ≤ A.re) (hAn : ‖A‖ ≤ 3*ε)
    (hB : ∀ k, ‖B k‖ ≤ 32*ε*weight N H k) :
    0 < (Complex.exp (I*(θ:ℂ))*(A+∑' k, B k)).re := by
  let E := Complex.exp (I*(θ:ℂ))
  let T := ∑' k, B k
  have w := sum_higher_modes hN hH
  have Tbound : ‖T‖ ≤ 32*ε/600 := calc
    _ ≤ (32*ε)*(∑' k, weight N H k) := tsum_of_norm_bounded (w.1.hasSum.mul_left _) hB
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left w.2 (show 0 ≤ 32*ε by positivity)]
  have En : ‖E‖ = 1 := by
    rw [norm_exp]
    simp [Complex.mul_re]
  have Ec : ‖E-1‖ ≤ 1/250 := by
    have q := (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ))
    rw [Real.norm_eq_abs] at q
    exact q.trans hθ
  have Abound : ‖(E-1)*A‖ ≤ (1/250:ℝ)*(3*ε) := by
    rw [norm_mul]
    exact mul_le_mul Ec hAn (norm_nonneg _) (by norm_num)
  have Tproj : |(E*T).re| ≤ 32*ε/600 := by
    apply (abs_re_le_norm _).trans
    rwa [norm_mul, En, one_mul]
  have Aproj : |((E-1)*A).re| ≤ (1/250:ℝ)*(3*ε) :=
    (abs_re_le_norm _).trans Abound
  change 0 < (E*(A+T)).re
  have eq : E*(A+T)=A+(E-1)*A+E*T := by ring
  rw [eq, add_re, add_re]
  linarith [(abs_le.mp Tproj).1,(abs_le.mp Aproj).1]

end GLZ.PoissonWeights
