module

public import GLZ.WaveNormalized
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Absolute estimates for the normalized confluent hypergeometric
amplitude on the right half-plane. -/

@[expose] public section

namespace GLZ.WaveNodes

open Complex Finset

noncomputable def hyperTerm (b r : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  let B := ((b:ℂ)+1)*s
  Gamma (1+B)*(((b*r:ℝ)*s^2)^n/((n.factorial:ℂ)*Gamma (1+B+n)))

private theorem shape_pos {b : ℝ} (hb : 0 < b) {s : ℂ} (hs : 0 < s.re) :
    0 < (((b:ℂ)+1)*s).re := by
  simp only [mul_re, add_re, ofReal_re, one_re, add_im, ofReal_im, one_im, add_zero, zero_mul, sub_zero]
  positivity

private theorem gamma_term_pos {b : ℝ} (hb : 0 < b) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    0 < (1+((b:ℂ)+1)*s+n).re := by
  have hb' := shape_pos hb hs
  rw [add_re, add_re, one_re, natCast_re]
  positivity

theorem hyperTerm_zero {b : ℝ} (hb : 0 < b) (r : ℝ) {s : ℂ} (hs : 0 < s.re) :
    hyperTerm b r s 0 = 1 := by
  have h := gamma_term_pos hb hs 0
  rw [Nat.cast_zero, add_zero] at h
  simp [hyperTerm, Gamma_ne_zero_of_re_pos h]

theorem hyperTerm_succ {b : ℝ} (hb : 0 < b) (r : ℝ) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    hyperTerm b r s (n+1) =
      hyperTerm b r s n*(((b*r:ℝ)*s^2)/(((n:ℂ)+1)*(1+((b:ℂ)+1)*s+n))) := by
  let B := ((b:ℂ)+1)*s
  have hp : 0 < (1+B+n).re := gamma_term_pos hb hs n
  have hZ : 1+B+n ≠ 0 := fun e => hp.ne' (by rw [e, zero_re])
  simp only [hyperTerm]
  have eq : 1+B+((n+1:ℕ):ℂ) = (1+B+(n:ℂ))+1 := by simp only [Nat.cast_add, Nat.cast_one, add_assoc]
  rw [eq, Gamma_add_one _ hZ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem hasSum_hyperTerm {b r : ℝ} (s : ℂ) :
    HasSum (hyperTerm b r s) (hyperFactor b r s) := by
  have hs := summable_pow_mul_regularizedHGFunCoeff_zero
    (b := ({1+((b:ℂ)+1)*s} : Multiset ℂ)) ((b*r:ℝ)*s^2)
  have ss : Summable fun n : ℕ => (((b*r:ℝ)*s^2)^n/((n.factorial:ℂ)*Gamma (1+((b:ℂ)+1)*s+n))) :=
    hs.congr fun n => by simp [regularizedHGFunCoeff, div_eq_mul_inv]
  rw [hyperFactor, regularized_zero_one_eq]
  exact ss.hasSum.mul_left _

theorem norm_ofReal_add_le {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖z‖ ≤ ‖z+(t:ℂ)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, add_im, ofReal_im,
    ofReal_re, add_zero]
  nlinarith [mul_nonneg hz ht, sq_nonneg t]

theorem hyper_ratio_bound {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) {s : ℂ}
    (hs : 0 < s.re) (n : ℕ) :
    ‖((b*r:ℝ)*s^2)/(((n:ℂ)+1)*(1+((b:ℂ)+1)*s+n))‖ ≤ r*‖s‖/((n:ℝ)+1) := by
  let B := ((b:ℂ)+1)*s
  have sb : 0 < ‖s‖ := norm_pos_iff.mpr (fun e => hs.ne' (by rw [e, zero_re]))
  have bp : 0 < b+1 := by positivity
  have Bnorm : ‖B‖ = (b+1)*‖s‖ := by
    dsimp only [B]
    rw [← ofReal_one, ← ofReal_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos bp]
  have H : ‖B‖ ≤ ‖1+B+(n:ℂ)‖ := by
    rw [show 1+B+(n:ℂ) = B+((n+1:ℝ):ℂ) by push_cast; ring]
    exact norm_ofReal_add_le (shape_pos hb hs).le (by positivity)
  have d : ‖((n:ℂ)+1)‖ = (n:ℝ)+1 := by
    rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  rw [norm_div, norm_mul ((n:ℂ)+1), d, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hb.le hr)]
  calc
    _ ≤ (b*r)*‖s‖^2/(((n:ℝ)+1)*((b+1)*‖s‖)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (Bnorm ▸ H) (by positivity)
    _ = (b/(b+1))*(r*‖s‖/((n:ℝ)+1)) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one bp).mpr (by linarith))

theorem norm_hyperTerm_le {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖hyperTerm b r s n‖ ≤ (r*‖s‖)^n/(n.factorial:ℝ) := by
  induction n with
  | zero => simp [hyperTerm_zero hb r hs]
  | succ n ih =>
    rw [hyperTerm_succ hb r hs, norm_mul]
    calc
      _ ≤ ((r*‖s‖)^n/(n.factorial:ℝ))*(r*‖s‖/((n:ℝ)+1)) :=
        mul_le_mul ih (hyper_ratio_bound hb hr hs n) (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring

/-- Uniform bound on the correction to the constant coefficient of the
hypergeometric amplitude. -/
theorem norm_hyperFactor_sub_one_le {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) {s : ℂ} (hs : 0 < s.re) :
    ‖hyperFactor b r s-1‖ ≤ Real.exp (r*‖s‖)-1 := by
  let R := r*‖s‖
  have expSum : HasSum (fun n : ℕ => R^n/(n.factorial:ℝ)) (Real.exp R) := by
    convert (Real.summable_pow_div_factorial R).hasSum using 1
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have h₁ := (hasSum_nat_add_iff' 1).mpr (hasSum_hyperTerm (b := b) (r := r) s)
  have h₂ := (hasSum_nat_add_iff' 1).mpr expSum
  simp only [sum_range_one, hyperTerm_zero hb r hs] at h₁
  simp only [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h₂
  rw [← h₁.tsum_eq]
  exact tsum_of_norm_bounded h₂ (fun n => norm_hyperTerm_le hb hr hs (n+1))

end GLZ.WaveNodes
