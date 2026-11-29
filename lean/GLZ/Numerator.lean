module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! The GLZ numerator, indexed by the numbers of retained and deleted barred letters.
The two indices vary independently. Original order is their sum. -/

@[expose] public section

namespace GLZ

open Polynomial

/-- Applying the Euler derivative to a rational generating series with denominator
`(1 - X)^d` replaces its numerator by this polynomial. -/
noncomputable def eulerStep {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) : R[X] :=
  X * ((1 - X) * derivative p + (d : R[X]) * p)

noncomputable def retain (h i : ℕ) (p : ℤ[X]) : ℤ[X] :=
  eulerStep (3*h + 2*i + 2) (eulerStep (3*h + 2*i + 1) p)

noncomputable def deleteBar (h i : ℕ) (p : ℤ[X]) : ℤ[X] :=
  eulerStep (3*h + 2*i + 1) p

/-- Original numerator, including the final factor of X at positive order. -/
noncomputable def numerator : ℕ → ℕ → ℤ[X]
  | 0, 0 => 1
  | h+1, 0 => retain h 0 (numerator h 0)
  | 0, i+1 => deleteBar 0 i (numerator 0 i)
  | h+1, i+1 =>
      retain h (i+1) (numerator h (i+1)) + deleteBar (h+1) i (numerator (h+1) i)
termination_by h i => h + i

/-- The paper's indexing: order k, number i of deleted bars. -/
noncomputable def A (k i : ℕ) : ℤ[X] := numerator (k-i) i

@[simp] theorem eulerStep_coeff_zero {R : Type*} [CommRing R] (d : ℕ) (p : R[X]) :
    (eulerStep d p).coeff 0 = 0 := by simp [eulerStep]

theorem eulerStep_coeff_succ {R : Type*} [CommRing R] (d j : ℕ) (p : R[X]) :
    (eulerStep d p).coeff (j+1) =
      (j+1 : R) * p.coeff (j+1) + ((d:R)-j) * p.coeff j := by
  simp only [eulerStep, sub_mul, one_mul, coeff_X_mul, coeff_add,
    coeff_sub, coeff_natCast_mul, coeff_derivative]
  cases j <;> simp [coeff_X_mul, coeff_derivative]
  ring

@[simp] theorem numerator_coeff_zero (h i : ℕ) :
    (numerator h i).coeff 0 = if h+i = 0 then 1 else 0 := by
  cases h <;> cases i <;> simp [numerator, retain, deleteBar]

theorem numerator_coeff_one (h i : ℕ) (hk : 0 < h+i) :
    (numerator h i).coeff 1 = (Nat.choose (h+i) i : ℤ) := by
  induction h, i using numerator.induct with
  | case1 => omega
  | case2 h ih =>
    cases h with
    | zero =>
      rw [numerator, numerator]
      simp [retain, eulerStep_coeff_succ, Polynomial.coeff_one]
    | succ h =>
      rw [numerator]
      simp [retain, eulerStep_coeff_succ, ih (by omega)]
  | case3 i ih =>
    cases i with
    | zero =>
      rw [numerator, numerator]
      simp [deleteBar, eulerStep_coeff_succ, Polynomial.coeff_one]
    | succ i =>
      rw [numerator]
      simp [deleteBar, eulerStep_coeff_succ, ih (by omega)]
  | case4 h i ih₁ ih₂ =>
    rw [numerator, coeff_add]
    simp only [retain, deleteBar, eulerStep_coeff_succ, Nat.cast_zero,
      zero_add, one_mul, sub_zero, eulerStep_coeff_zero, mul_zero, add_zero]
    rw [ih₁ (by omega), ih₂ (by omega)]
    simp only [numerator_coeff_zero, Nat.add_eq_zero_iff, Nat.succ_ne_zero,
      and_false, false_and, ite_false, mul_zero, add_zero]
    rw [show h+1+(i+1) = (h+1+i)+1 by omega, Nat.choose_succ_succ]
    push_cast
    rw [show h+(i+1) = h+1+i by omega]
    ring


/-- Coefficients of a given degree, with a strict leading coefficient. -/
structure Shape (p : ℤ[X]) (n : ℕ) : Prop where
  nonneg : ∀ j, 0 ≤ p.coeff j
  above : ∀ j, n < j → p.coeff j = 0
  top : 0 < p.coeff n

theorem Shape.step {p : ℤ[X]} {n d : ℕ} (hp : Shape p n) (hd : n < d) :
    Shape (eulerStep d p) (n+1) where
  nonneg j := by
    cases j with
    | zero => simp
    | succ j =>
      rw [eulerStep_coeff_succ]
      by_cases hj : j ≤ n
      · have h : (0:ℤ) ≤ d - (j:ℤ) := by omega
        exact add_nonneg (mul_nonneg (by positivity) (hp.nonneg _))
          (mul_nonneg h (hp.nonneg _))
      · rw [hp.above _ (by omega), hp.above _ (by omega)]
        simp
  above j hj := by
    cases j with
    | zero => omega
    | succ j => simp [eulerStep_coeff_succ, hp.above j (by omega), hp.above (j+1) (by omega)]
  top := by
    rw [eulerStep_coeff_succ, hp.above _ (by omega), mul_zero, zero_add]
    exact mul_pos (by omega) hp.top

theorem Shape.add {p q : ℤ[X]} {n : ℕ} (hp : Shape p n) (hq : Shape q n) :
    Shape (p+q) n where
  nonneg j := by simpa using add_nonneg (hp.nonneg j) (hq.nonneg j)
  above j hj := by simp [hp.above j hj, hq.above j hj]
  top := by simpa using add_pos hp.top hq.top

theorem numerator_shape (h i : ℕ) : Shape (numerator h i) (2*h+i) := by
  induction h, i using numerator.induct with
  | case1 =>
    rw [numerator]
    constructor
    · intro j; simp [Polynomial.coeff_one]; split <;> decide
    · intro j hj; simp [Polynomial.coeff_one, show j ≠ 0 by omega]
    · simp
  | case2 h ih =>
    rw [numerator, retain]
    convert (ih.step (d := 3*h+2*0+1) (by omega)).step (d := 3*h+2*0+2) (by omega) using 1
  | case3 i ih =>
    rw [numerator, deleteBar]
    exact ih.step (by omega)
  | case4 h i ih₁ ih₂ =>
    rw [numerator, retain, deleteBar]
    apply Shape.add
    · convert (ih₁.step (d := 3*h+2*(i+1)+1) (by omega)).step
          (d := 3*h+2*(i+1)+2) (by omega) using 1
      omega
    · exact ih₂.step (by omega)

theorem numerator_natDegree (h i : ℕ) : (numerator h i).natDegree = 2*h+i :=
  le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr (numerator_shape h i).above)
    (le_natDegree_of_ne_zero (numerator_shape h i).top.ne')

theorem numerator_ne_zero (h i : ℕ) : numerator h i ≠ 0 := by
  intro hz
  simpa [hz] using (numerator_shape h i).top

theorem zero_simple (h i : ℕ) (hk : 0 < h+i) :
    (numerator h i).rootMultiplicity 0 = 1 := by
  have hp := numerator_ne_zero h i
  have hc : (numerator h i).coeff 1 ≠ 0 := by
    rw [numerator_coeff_one _ _ hk]
    exact_mod_cast (Nat.choose_pos (by omega : i ≤ h+i)).ne'
  have hz : (numerator h i).coeff 0 = 0 := by rw [numerator_coeff_zero, ite_eq_right (by omega)]
  have h₁ : 1 ≤ (numerator h i).rootMultiplicity 0 := by
    rw [le_rootMultiplicity_iff hp]
    simpa [X_dvd_iff] using hz
  have h₂ : ¬ 2 ≤ (numerator h i).rootMultiplicity 0 := by
    rw [le_rootMultiplicity_iff hp]
    simpa [X_pow_dvd_iff] using fun hh : ∀ j < 2, (numerator h i).coeff j = 0 =>
      hc (hh 1 (by decide))
  omega

end GLZ
