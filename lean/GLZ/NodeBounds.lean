module

public import GLZ.Mobius
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Analysis.Complex.Exponential

/-! Uniform bounds on the actual GLZ generating-function nodes, including the
odd-order regime where the two characteristic velocities can approach each other.
Comparison with the ordinary Stirling recurrence uses only nonnegative terms. -/

@[expose] public section

namespace GLZ.NodeBounds

open PowerSeries

noncomputable def value (c : ℝ) (n m : ℕ) := PowerSeries.coeff m (diagonalSeries n c)

def fib (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n+2 => fib c (n+1)+c*fib c n

noncomputable def stir (n m : ℕ) : ℝ := (Nat.stirlingSecond (n+m) m : ℝ)

theorem fib_pos {c : ℝ} (hc : 0 ≤ c) : ∀ n, 0 < fib c n
  | 0 => by simp [fib]
  | 1 => by simp [fib]
  | n+2 => add_pos_of_pos_of_nonneg (fib_pos hc (n+1)) (mul_nonneg hc (fib_pos hc n).le)

private theorem theta_coeff (m : ℕ) (p : PowerSeries ℝ) : coeff m (eulerSeries p) = m*coeff m p := by
  cases m with
  | zero => simp [eulerSeries]
  | succ m => simp [eulerSeries,coeff_succ_X_mul,coeff_derivative,mul_comm]

theorem value_zero (c : ℝ) (m : ℕ) : value c 0 m = 1 := by simp [value,diagonalSeries_zero]

theorem value_at_zero (c : ℝ) (n : ℕ) : value c (n+1) 0 = 0 := by
  cases n with
  | zero =>
    have h := congrArg (coeff 0) (diagonalSeries_one c)
    simpa [value,sub_mul,theta_coeff] using h
  | succ n =>
    have h := congrArg (coeff 0) (diagonalSeries_recurrence n c)
    simpa only [value,sub_mul,one_mul,map_sub,coeff_zero_X_mul,sub_zero,map_add,coeff_C_mul,theta_coeff,Nat.cast_zero,zero_mul,mul_zero,add_zero] using h

theorem value_one_succ (c : ℝ) (m : ℕ) :
    value c 1 (m+1) = value c 1 m + (m+1:ℝ) := by
  have h := congrArg (coeff (m+1)) (diagonalSeries_one c)
  simp only [sub_mul,one_mul,map_sub,coeff_succ_X_mul,theta_coeff,Nat.cast_add_one,diagonalSeries_zero,coeff_mk,Pi.one_apply,mul_one] at h
  unfold value
  linarith

theorem value_succ (c : ℝ) (n m : ℕ) :
    value c (n+2) (m+1) = value c (n+2) m + ((m:ℝ)+1)*value c (n+1) (m+1) +
      c*((m:ℝ)+1)^2*value c n (m+1) := by
  have h := congrArg (coeff (m+1)) (diagonalSeries_recurrence n c)
  simp only [sub_mul,one_mul,map_sub,coeff_succ_X_mul,map_add,coeff_C_mul,theta_coeff,Nat.cast_add_one] at h
  unfold value
  linear_combination h

private theorem stir_step (n m : ℕ) :
    stir (n+1) (m+1) = stir (n+1) m + ((m:ℝ)+1)*stir n (m+1) := by
  simp only [stir,show n+1+(m+1) = (n+(m+1))+1 by omega,
    Nat.stirlingSecond_succ_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_one,show n+1+m = n+(m+1) by omega]
  ring

private theorem stir_nonneg (n m : ℕ) : 0 ≤ stir n m := by unfold stir; positivity

/-- The lower bound keeps the single last-node contribution. The upper bound
compares against the unweighted Stirling numbers, uniformly in c. -/
theorem node_bounds {c : ℝ} (hc : 0 ≤ c) : ∀ n m : ℕ,
    fib c n*(m:ℝ)^n ≤ value c n m ∧ value c n m ≤ fib c n*stir n m
  | 0,m => by simp [fib,stir,value_zero,Nat.stirlingSecond_self]
  | n+1,0 => by simp [value_at_zero,stir]
  | 1,m+1 => by
    obtain ⟨lo,hi⟩ := node_bounds hc 1 m
    rw [value_one_succ,stir_step,fib]
    simp only [fib,one_mul,pow_one] at lo hi
    simp only [show stir 0 (m+1) = 1 by simp [stir,Nat.stirlingSecond_self],mul_one,one_mul,Nat.cast_add_one,pow_one]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
  | n+2,m+1 => by
    obtain ⟨al,au⟩ := node_bounds hc (n+2) m
    obtain ⟨bl,bu⟩ := node_bounds hc (n+1) (m+1)
    obtain ⟨cl,cu⟩ := node_bounds hc n (m+1)
    have na := (mul_nonneg (fib_pos hc (n+2)).le (pow_nonneg (Nat.cast_nonneg m) _)).trans al
    let t : ℝ := (m:ℝ)+1
    have tp : 0 ≤ t := by dsimp [t]; positivity
    have cp : 0 ≤ c*t^2 := mul_nonneg hc (sq_nonneg _)
    have st : t*stir n (m+1) ≤ stir (n+1) (m+1) := by rw [stir_step]; linarith [stir_nonneg (n+1) m]
    have w : c*fib c n*t * (t*stir n (m+1)) ≤ c*fib c n*t*stir (n+1) (m+1) :=
      mul_le_mul_of_nonneg_left st (mul_nonneg (mul_nonneg hc (fib_pos hc n).le) tp)
    simp only [Nat.cast_add_one,← show t = (m:ℝ)+1 from rfl] at bl bu cl cu ⊢
    rw [value_succ,stir_step]
    change _ ≤ value c (n+2) m + t*value c (n+1) (m+1)+c*t^2*value c n (m+1) ∧
      _ ≤ fib c (n+2)*(stir (n+2) m+t*stir (n+1) (m+1))
    constructor
    · rw [fib,pow_succ t (n+1),pow_succ t n]
      linear_combination na + mul_le_mul_of_nonneg_left bl tp + mul_le_mul_of_nonneg_left cl cp
    · rw [fib] at au ⊢
      linear_combination au + mul_le_mul_of_nonneg_left bu tp + mul_le_mul_of_nonneg_left cu cp + w
termination_by n m => n+m

theorem stir_factorial_bound (n m : ℕ) :
    stir n m * (m.factorial:ℝ) ≤ (m:ℝ)^(n+m) := by
  have h : Nat.stirlingSecond (n+m) m * m.descFactorial m ≤ m^(n+m) := by
    rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
    exact Finset.single_le_sum (f := fun j => Nat.stirlingSecond (n+m) j * m.descFactorial j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.descFactorial_self] at h
  unfold stir
  exact_mod_cast h

theorem uniform_envelope {c : ℝ} (hc : 0 ≤ c) (n m : ℕ) :
    fib c n*(m:ℝ)^n ≤ value c n m ∧
    value c n m ≤ fib c n*(m:ℝ)^n*Real.exp m := by
  obtain ⟨lo,up⟩ := node_bounds hc n m
  have f : (0:ℝ) < m.factorial := by positivity
  have st := (le_div_iff₀ f).mpr (stir_factorial_bound n m)
  rw [pow_add,mul_div_assoc] at st
  have he := Real.pow_div_factorial_le_exp (m:ℝ) (Nat.cast_nonneg (α := ℝ) m) m
  refine ⟨lo,up.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (st.trans (mul_le_mul_of_nonneg_left he (by positivity))) (fib_pos hc _).le

end GLZ.NodeBounds
