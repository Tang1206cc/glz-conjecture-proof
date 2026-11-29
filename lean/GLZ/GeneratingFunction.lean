module

public import GLZ.Numerator
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination

/-! Identification with the Jacobi–Stirling generating function, in formal power
series over the integers. No analytic convergence assumptions enter this identity. -/

@[expose] public section

namespace GLZ

open Polynomial
open scoped PowerSeries

/-- Jacobi–Stirling numbers of the second kind, with polynomial parameter X.
The arguments are the two original indices, not an order/deletion pair. -/
noncomputable def jacobiStirling : ℕ → ℕ → ℤ[X]
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, m+1 => jacobiStirling n m +
      (((m+1 : ℕ) : ℤ[X])^2 + X * ((m+1 : ℕ) : ℤ[X])) * jacobiStirling n (m+1)

private theorem jacobi_above {n m : ℕ} (hm : n < m) : jacobiStirling n m = 0 := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [jacobiStirling]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => simp [jacobiStirling, ih (show n < m by omega),
        ih (show n < m+1 by omega)]

@[simp] theorem jacobi_diag (m : ℕ) : jacobiStirling m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [jacobiStirling, ih, jacobi_above (Nat.lt_succ_self m)]

private noncomputable def nodeWeight (m : ℕ) : ℤ[X] := (m : ℤ[X])^2 + X*(m : ℤ[X])

private theorem diagonal_step (k m : ℕ) :
    jacobiStirling (m+1+(k+1)) (m+1) = jacobiStirling (m+(k+1)) m +
      nodeWeight (m+1) * jacobiStirling (m+1+k) (m+1) := by
  rw [show m+1+(k+1) = (m+(k+1))+1 by omega, jacobiStirling]
  rw [show m+1+k = m+(k+1) by omega]
  rfl

private theorem weight_coeff_zero (m : ℕ) (p : ℤ[X]) :
    (nodeWeight m * p).coeff 0 = (m:ℤ)^2 * p.coeff 0 := by
  simp [nodeWeight, add_mul, pow_two, mul_assoc]

private theorem weight_coeff_succ (m j : ℕ) (p : ℤ[X]) :
    (nodeWeight m * p).coeff (j+1) = (m:ℤ)^2 * p.coeff (j+1) + m * p.coeff j := by
  simp [nodeWeight, add_mul, pow_two, mul_assoc, coeff_X_mul]

private theorem diag_coeff_above (k m j : ℕ) (hj : k < j) :
    (jacobiStirling (m+k) m).coeff j = 0 := by
  induction k generalizing m j with
  | zero => simp [Polynomial.coeff_one, show j ≠ 0 by omega]
  | succ k ih =>
    induction m with
    | zero => simp [jacobiStirling]
    | succ m ihm =>
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      rw [diagonal_step, coeff_add, ihm, weight_coeff_succ, ih _ _ (by omega),
        ih _ _ (by omega)]
      simp

/-- The coefficient [z^i] JS(m+k,m;z) summed over m. -/
noncomputable def series (h i : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => (jacobiStirling (m+(h+i)) m).coeff i

private noncomputable abbrev den : PowerSeries ℤ := 1 - PowerSeries.X
private noncomputable def theta (f : PowerSeries ℤ) := PowerSeries.X * PowerSeries.derivative f

private theorem theta_coeff (f : PowerSeries ℤ) (m : ℕ) :
    PowerSeries.coeff m (theta f) = m * PowerSeries.coeff m f := by
  cases m with
  | zero => simp [theta]
  | succ n => simp [theta, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]

private theorem den_coeff_succ (f : PowerSeries ℤ) (m : ℕ) :
    PowerSeries.coeff (m+1) (den*f) = PowerSeries.coeff (m+1) f - PowerSeries.coeff m f := by
  simp [den, sub_mul, PowerSeries.coeff_succ_X_mul]

private theorem den_coeff_zero (f : PowerSeries ℤ) :
    PowerSeries.coeff 0 (den*f) = PowerSeries.coeff 0 f := by simp [den, sub_mul]

private theorem series_retain (h : ℕ) :
    den * series (h+1) 0 = theta (theta (series h 0)) := by
  ext m
  cases m with
  | zero =>
    simp only [den_coeff_zero, theta_coeff, Nat.cast_zero, zero_mul]
    simp [series, jacobiStirling]
  | succ m =>
    simp only [den_coeff_succ, theta_coeff, series, PowerSeries.coeff_mk, add_zero]
    rw [diagonal_step, coeff_add, weight_coeff_zero]
    ring

private theorem series_delete (i : ℕ) :
    den * series 0 (i+1) = theta (series 0 i) := by
  ext m
  cases m with
  | zero =>
    simp only [den_coeff_zero, theta_coeff, Nat.cast_zero, zero_mul]
    simp [series, jacobiStirling]
  | succ m =>
    simp only [den_coeff_succ, theta_coeff, series, PowerSeries.coeff_mk, Nat.zero_add]
    rw [diagonal_step, coeff_add, weight_coeff_succ, diag_coeff_above i (m+1) (i+1) (by omega)]
    ring

private theorem series_both (h i : ℕ) :
    den * series (h+1) (i+1) = theta (theta (series h (i+1))) + theta (series (h+1) i) := by
  ext m
  cases m with
  | zero =>
    simp only [den_coeff_zero, map_add, theta_coeff, Nat.cast_zero, zero_mul, zero_add]
    simp [series, jacobiStirling]
  | succ m =>
    simp only [den_coeff_succ, map_add, theta_coeff, series, PowerSeries.coeff_mk]
    rw [show h+1+(i+1) = (h+(i+1))+1 by omega, diagonal_step, coeff_add, weight_coeff_succ,
      show h+1+i = h+(i+1) by omega]
    ring

/-- The finite difference of the node coefficient, with both boundary cases. -/
theorem node_difference (h i m : ℕ) (hk : 0 < h+i) :
    PowerSeries.coeff (m+1) (series h i) - PowerSeries.coeff m (series h i) =
      (if h = 0 then 0 else ((m:ℤ)+1)^2 * PowerSeries.coeff (m+1) (series (h-1) i)) +
      (if i = 0 then 0 else ((m:ℤ)+1) * PowerSeries.coeff (m+1) (series h (i-1))) := by
  cases h with
  | zero =>
    cases i with
    | zero => omega
    | succ i =>
      simpa only [den_coeff_succ, theta_coeff, Nat.cast_add, Nat.cast_one, ite_true,
        Nat.succ_ne_zero, ite_false, zero_add, Nat.add_sub_cancel] using
        congrArg (PowerSeries.coeff (m+1)) (series_delete i)
  | succ h =>
    cases i with
    | zero =>
      simpa only [den_coeff_succ, theta_coeff, Nat.cast_add, Nat.cast_one, ite_true,
        Nat.succ_ne_zero, ite_false, add_zero, Nat.add_sub_cancel, pow_two, mul_assoc] using
        congrArg (PowerSeries.coeff (m+1)) (series_retain h)
    | succ i =>
      simpa only [den_coeff_succ, map_add, theta_coeff, Nat.cast_add, Nat.cast_one,
        Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, pow_two, mul_assoc] using
        congrArg (PowerSeries.coeff (m+1)) (series_both h i)

theorem node_zero (h i : ℕ) (hk : 0 < h+i) : PowerSeries.coeff 0 (series h i) = 0 := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp [series, hj, jacobiStirling]

private theorem cleared_step {d : ℕ} {f : PowerSeries ℤ} {p : ℤ[X]}
    (hf : den^d * f = (p : PowerSeries ℤ)) :
    den^(d+1) * theta f = ((eulerStep d p : ℤ[X]) : PowerSeries ℤ) := by
  have hd : den * PowerSeries.derivative (den^d) = -(d : PowerSeries ℤ) * den^d := by
    cases d with
    | zero => simp
    | succ d =>
      rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, pow_succ]
      simp only [den, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X]
      ring
  have hder := congrArg PowerSeries.derivative hf
  rw [Derivation.leibniz, PowerSeries.derivative_coe] at hder
  have hc : (((d : ℤ[X]) : PowerSeries ℤ)) = (d : PowerSeries ℤ) :=
    map_natCast Polynomial.coeToPowerSeries.ringHom d
  simp only [eulerStep, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_add,
    Polynomial.coe_sub, Polynomial.coe_one, hc, ← hder, ← hf, smul_eq_mul]
  change den^(d+1) * (PowerSeries.X * PowerSeries.derivative f) =
    PowerSeries.X * (den * (den^d * PowerSeries.derivative f + f * PowerSeries.derivative (den^d))
      + (d : PowerSeries ℤ) * (den^d * f))
  linear_combination -PowerSeries.X * f * hd

/-- The denominator-cleared form of GLZ's defining series, including order zero. -/
theorem generating_function (h i : ℕ) :
    (1-PowerSeries.X : PowerSeries ℤ)^(3*h+2*i+1) * series h i = (numerator h i : PowerSeries ℤ) := by
  change den^(3*h+2*i+1) * series h i = _
  induction h, i using numerator.induct with
  | case1 =>
    simp only [numerator, Nat.mul_zero, Nat.zero_add, pow_one, Polynomial.coe_one]
    have hs : series 0 0 = PowerSeries.mk 1 := by ext n; simp [series]
    rw [hs, mul_comm]
    exact PowerSeries.mk_one_mul_one_sub_eq_one ℤ
  | case2 h ih =>
    rw [numerator, retain]
    convert (cleared_step (cleared_step ih)) using 1
    · rw [← series_retain, ← mul_assoc, ← pow_succ]
      congr 2
  | case3 i ih =>
    rw [numerator, deleteBar]
    convert cleared_step ih using 1
    · rw [← series_delete, ← mul_assoc, ← pow_succ]
      congr 2
  | case4 h i ih₁ ih₂ =>
    rw [numerator, retain, deleteBar, Polynomial.coe_add,
      ← cleared_step (cleared_step ih₁), ← cleared_step ih₂]
    have he : 3*h+2*(i+1)+1+1+1 = 3*(h+1)+2*i+1+1 := by omega
    rw [he, ← mul_add, ← series_both, ← mul_assoc, ← pow_succ]
    congr 2

/-- The formal identity in the indices used in Conjecture 15. -/
theorem A_generating_function (k i : ℕ) (hi : i ≤ k) :
    (1-PowerSeries.X : PowerSeries ℤ)^(3*k-i+1) *
      PowerSeries.mk (fun m => (jacobiStirling (m+k) m).coeff i) = (A k i : PowerSeries ℤ) := by
  simpa only [A, series, Nat.sub_add_cancel hi,
    show 3*(k-i)+2*i+1 = 3*k-i+1 by omega] using generating_function (k-i) i

end GLZ
