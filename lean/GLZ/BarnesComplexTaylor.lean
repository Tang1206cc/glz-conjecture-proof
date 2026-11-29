module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.Exponential

/-! Quantitative complex Taylor bounds for the centered Barnes action
on the disk used for the local contour deformation. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex
open scoped Nat

private theorem factorial_two_step_bound (m n : ℕ) :
    m.factorial*((m+1)*(m+2))^n ≤ (m+2*n)! := by
  induction n with
  | zero => simp
  | succ n ih =>
    have c : (m+1)*(m+2) ≤ (m+2*n+1)*(m+2*n+2) :=
      Nat.mul_le_mul (by omega) (by omega)
    calc
      _ = (m.factorial*((m+1)*(m+2))^n)*((m+1)*(m+2)) := by simp only [pow_succ,mul_assoc]
      _ ≤ (m+2*n)!*((m+2*n+1)*(m+2*n+2)) := Nat.mul_le_mul ih c
      _ = _ := by
        rw [show m+2*(n+1) = (m+2*n+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
        ring

private noncomputable def hyperbolicTail (m : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z^(m+2*n)/(↑((m+2*n)!) : ℂ)

private theorem hyperbolicTail_bound (m : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 3/4) :
    ‖hyperbolicTail m z‖ ≤
      (‖z‖^m/(m.factorial:ℝ))*(1-(9/16:ℝ)/(((m+1)*(m+2):ℕ):ℝ))⁻¹ := by
  let A : ℝ := ((m+1)*(m+2):ℕ)
  let C := ‖z‖^m/(m.factorial:ℝ)
  let q := (9/16:ℝ)/A
  have Ap : 0 < A := by unfold A; positivity
  have A₁ : 1 ≤ A := by
    unfold A
    exact_mod_cast (show 1 ≤ (m+1)*(m+2) from (show 0 < (m+1)*(m+2) by positivity))
  have q₀ : 0 ≤ q := by unfold q; positivity
  have q₁ : q < 1 := (div_lt_one Ap).mpr (by linarith only [A₁])
  have fact (n : ℕ) : (m.factorial:ℝ)*A^n ≤ ((m+2*n)!:ℝ) := by
    unfold A
    exact_mod_cast factorial_two_step_bound m n
  have h (n : ℕ) : ‖z^(m+2*n)/(↑((m+2*n)!) : ℂ)‖ ≤ C*q^n := by
    rw [norm_div,norm_pow,← ofReal_natCast,norm_real,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have x := div_le_div_of_nonneg_left (show 0 ≤ ‖z‖^(m+2*n) by positivity)
      (show 0 < (m.factorial:ℝ)*A^n by positivity) (fact n)
    apply x.trans
    have e : ‖z‖^(m+2*n)/((m.factorial:ℝ)*A^n) = C*(‖z‖^2/A)^n := by
      rw [pow_add,pow_mul,div_pow]
      unfold C
      simp only [div_eq_mul_inv,mul_inv]
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by unfold C; positivity)
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ Ap.le
    exact (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq (by norm_num)
  have s := (summable_geometric_of_lt_one q₀ q₁).mul_left C
  have M := tsum_of_norm_bounded s.hasSum h
  rw [tsum_mul_left,tsum_geometric_of_lt_one q₀ q₁] at M
  exact M

theorem norm_cosh_sub_quartic {z : ℂ} (hz : ‖z‖ ≤ 3/4) :
    ‖Complex.cosh z-1-z^2/2-z^4/24‖ ≤ ‖z‖^6/700 := by
  have H := (Complex.hasSum_cosh z).summable.sum_add_tsum_nat_add 3
  rw [← Complex.cosh_eq_tsum] at H
  have T : (∑' n : ℕ, z^(2*(n+3))/(↑((2*(n+3))!) : ℂ)) = hyperbolicTail 6 z := by
    unfold hyperbolicTail
    congr 1
    funext n
    rw [show 2*(n+3) = 6+2*n by omega]
  rw [T] at H
  have E : Complex.cosh z-1-z^2/2-z^4/24 = hyperbolicTail 6 z := by
    rw [← H]
    norm_num [Finset.sum_range_succ,Nat.factorial]
    ring
  rw [E]
  have q := hyperbolicTail_bound 6 hz
  norm_num [Nat.factorial] at q
  linarith only [q,pow_nonneg (norm_nonneg z) 6]

theorem norm_sinh_sub_cubic {z : ℂ} (hz : ‖z‖ ≤ 3/4) :
    ‖Complex.sinh z-z-z^3/6‖ ≤ ‖z‖^5/100 := by
  have H := (Complex.hasSum_sinh z).summable.sum_add_tsum_nat_add 2
  rw [← Complex.sinh_eq_tsum] at H
  have T : (∑' n : ℕ, z^(2*(n+2)+1)/(↑((2*(n+2)+1)!) : ℂ)) = hyperbolicTail 5 z := by
    unfold hyperbolicTail
    congr 1
    funext n
    rw [show 2*(n+2)+1 = 5+2*n by omega]
  rw [T] at H
  have E : Complex.sinh z-z-z^3/6 = hyperbolicTail 5 z := by
    rw [← H]
    norm_num [Finset.sum_range_succ,Nat.factorial]
    ring
  rw [E]
  have q := hyperbolicTail_bound 5 hz
  norm_num [Nat.factorial] at q
  linarith only [q,pow_nonneg (norm_nonneg z) 5]

theorem norm_cosh_sub_quadratic {z : ℂ} (hz : ‖z‖ ≤ 3/4) :
    ‖Complex.cosh z-1-z^2/2‖ ≤ (9/200)*‖z‖^4 := by
  have S := norm_add_le (Complex.cosh z-1-z^2/2-z^4/24) (z^4/24)
  rw [sub_add_cancel,norm_div,norm_pow,show ‖(24:ℂ)‖ = 24 by norm_num] at S
  have H := norm_cosh_sub_quartic hz
  have E := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2)
    (pow_nonneg (norm_nonneg z) 4)
  nlinarith only [S,H,E,pow_nonneg (norm_nonneg z) 4]

theorem norm_sinh_sub_linear {z : ℂ} (hz : ‖z‖ ≤ 3/4) :
    ‖Complex.sinh z-z‖ ≤ (9/50)*‖z‖^3 := by
  have S := norm_add_le (Complex.sinh z-z-z^3/6) (z^3/6)
  rw [sub_add_cancel,norm_div,norm_pow,show ‖(6:ℂ)‖ = 6 by norm_num] at S
  have H := norm_sinh_sub_cubic hz
  have E := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2)
    (pow_nonneg (norm_nonneg z) 3)
  nlinarith only [S,H,E,pow_nonneg (norm_nonneg z) 3]

end GLZ.WaveNodes
