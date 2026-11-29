module

public import GLZ.SpectralRecurrence
import Mathlib.Algebra.Polynomial.Derivation

/-! The change of variable s = 1 / (1-x), in the polynomial recurrence and
in evaluations of the spectral pencil. It uses only algebraic identities. -/

@[expose] public section

namespace GLZ

open Polynomial
open scoped PowerSeries

/-- Euler differentiation in the polynomial variable s. -/
noncomputable def mobiusEuler (p : ℝ[X]) : ℝ[X] :=
  X*(X-1)*p.derivative

/-- The pair in the first-order spectral recurrence. -/
noncomputable def mobiusPair (c : ℝ) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (X,X)
  | n+1 =>
    let (f,g) := mobiusPair c n
    let next := X * mobiusEuler g
    (next, next + C c * mobiusEuler f)

/-- The power series representing the coordinate s. -/
noncomputable def geom : PowerSeries ℝ := PowerSeries.mk 1

private theorem geom_mul_den : geom * (1-PowerSeries.X) = 1 :=
  PowerSeries.mk_one_mul_one_sub_eq_one ℝ

private theorem deriv_geom : PowerSeries.derivative geom = geom^2 := by
  have he := congrArg PowerSeries.derivative geom_mul_den
  simp [Derivation.leibniz, smul_eq_mul] at he
  linear_combination geom * he - PowerSeries.derivative geom * geom_mul_den

private theorem geom_euler (p : ℝ[X]) :
    aeval geom (mobiusEuler p) = eulerSeries (aeval geom p) := by
  simp only [mobiusEuler, map_mul, aeval_X, map_sub, map_one, eulerSeries,
    Derivation.comp_aeval_eq, smul_eq_mul, deriv_geom]
  linear_combination (geom * aeval geom p.derivative) * geom_mul_den

/-- The formal series of 1/(1-x) after replacing x by the inverse variable. -/
noncomputable def inverseGeom : PowerSeries ℝ := -(PowerSeries.X*geom)

theorem inverseGeom_mul_den : inverseGeom * (1-PowerSeries.X) = -PowerSeries.X := by
  rw [inverseGeom, neg_mul, mul_assoc, geom_mul_den, mul_one]

theorem inverseGeom_euler (p : ℝ[X]) :
    aeval inverseGeom (mobiusEuler p) = -eulerSeries (aeval inverseGeom p) := by
  have h : inverseGeom = 1-geom := by
    unfold inverseGeom
    linear_combination geom_mul_den
  simp only [mobiusEuler, map_mul, aeval_X, map_sub, map_one, eulerSeries,
    Derivation.comp_aeval_eq, smul_eq_mul, h, deriv_geom, PowerSeries.derivative_one, zero_sub]
  linear_combination (geom * aeval (1-geom : PowerSeries ℝ) p.derivative) * geom_mul_den

theorem diagonalSeries_zero (c : ℝ) : diagonalSeries 0 c = PowerSeries.mk 1 := by
  have h : series 0 0 = PowerSeries.mk 1 := by ext n; simp [series]
  ext n
  simp [diagonalSeries, h, PowerSeries.coeff_map]

private noncomputable def correction (c : ℝ) : ℕ → PowerSeries ℝ
  | 0 => 0
  | j+1 => PowerSeries.C c * eulerSeries (diagonalSeries j c)

private theorem pair_series_aux (c : ℝ) (n : ℕ) :
    aeval geom (mobiusPair c n).1 = diagonalSeries n c ∧
    aeval geom (mobiusPair c n).2 = diagonalSeries n c +
      correction c n := by
  induction n with
  | zero => simp [mobiusPair, diagonalSeries_zero, geom, correction]
  | succ n ih =>
    have step : aeval geom (X * mobiusEuler (mobiusPair c n).2) = diagonalSeries (n+1) c := by
      rw [map_mul, aeval_X, geom_euler, ih.2]
      suffices H : (1-PowerSeries.X : PowerSeries ℝ) * diagonalSeries (n+1) c =
          eulerSeries (diagonalSeries n c + correction c n) by
        rw [← H, ← mul_assoc, geom_mul_den, one_mul]
      cases n with
      | zero => simpa [correction] using diagonalSeries_one c
      | succ j =>
        simpa [correction, eulerSeries, Derivation.leibniz, smul_eq_mul, mul_add, mul_left_comm,
          mul_assoc, mul_comm] using diagonalSeries_recurrence j c
    refine ⟨step, ?_⟩
    change aeval geom (X * mobiusEuler (mobiusPair c n).2 + C c * mobiusEuler (mobiusPair c n).1) = _
    rw [map_add, step, map_mul, aeval_C, geom_euler, ih.1]
    rfl

/-- Substitution recovers the original series on every diagonal. -/
theorem mobiusPair_series (c : ℝ) (n : ℕ) :
    aeval geom (mobiusPair c n).1 = diagonalSeries n c := (pair_series_aux c n).1

private theorem mobiusEuler_degree {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ 2*n+1) :
    (mobiusEuler p).natDegree ≤ 2*n+2 := by
  have hl : (X-1 : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hd := natDegree_derivative_le p
  change (X * (X-1) * p.derivative).natDegree ≤ _
  apply natDegree_mul_le.trans
  have he : (X * (X-1) : ℝ[X]).natDegree ≤ 2 := natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  omega

theorem mobiusPair_degree (c : ℝ) (n : ℕ) :
    (mobiusPair c n).1.natDegree ≤ 2*n+1 ∧ (mobiusPair c n).2.natDegree ≤ 2*n+1 := by
  induction n with
  | zero => simp [mobiusPair]
  | succ n ih =>
    have hg := mobiusEuler_degree ih.2
    have hf := mobiusEuler_degree ih.1
    have hn : (X * mobiusEuler (mobiusPair c n).2).natDegree ≤ 2*(n+1)+1 :=
      natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    refine ⟨hn, (natDegree_add_le _ _).trans (max_le hn ?_)⟩
    exact natDegree_mul_le.trans (by rw [natDegree_C]; omega)

/-- Clearing the denominator in p(1/(1-x)), to a prescribed degree. -/
noncomputable def mobiusClear (d : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (d+1), C (p.coeff j) * (1-X)^(d-j)

private theorem eval_clear {R : Type*} [CommRing R] [Algebra ℝ R]
    {p : ℝ[X]} {d : ℕ} (hd : p.natDegree ≤ d) (z s : R) (hs : (1-z)*s = 1) :
    aeval z (mobiusClear d p) = (1-z)^d * aeval s p := by
  rw [mobiusClear, map_sum, aeval_eq_sum_range' (by omega : p.natDegree < d+1) s, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have he : (1-z)^d * s^j = (1-z)^(d-j) := by
    nth_rw 1 [← Nat.sub_add_cancel (show j ≤ d by omega)]
    rw [pow_add, mul_assoc, ← mul_pow, hs, one_pow, mul_one]
  simp only [map_mul, aeval_C, map_pow, map_sub, map_one, aeval_X, Algebra.smul_def]
  linear_combination -(algebraMap ℝ R (p.coeff j)) * he

/-- This identity holds as a polynomial, so it may be evaluated away from the
disk of convergence of the original power series. -/
theorem mobiusClear_pair (n : ℕ) (hn : 0 < n) (c : ℝ) :
    mobiusClear (2*n+1) (mobiusPair c n).1 = X * pencil n c := by
  have h := eval_clear (mobiusPair_degree c n).1 (PowerSeries.X : PowerSeries ℝ) geom
    (by rw [mul_comm]; exact geom_mul_den)
  rw [mobiusPair_series c n, pencil_generating_function n hn c] at h
  apply Polynomial.coe_injective ℝ
  simpa only [aeval_def, show algebraMap ℝ (PowerSeries ℝ) = PowerSeries.C by rfl,
    Polynomial.eval₂_C_X_eq_coe, Polynomial.coe_mul, Polynomial.coe_X] using h

/-- Exact evaluation identity wherever the Möbius coordinate is defined. -/
theorem mobiusPair_eval {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ} (hn : 0 < n)
    (c : ℝ) (x s : R) (hs : (1-x)*s = 1) :
    x * aeval x (pencil n c) = (1-x)^(2*n+1) * aeval s (mobiusPair c n).1 := by
  simpa only [mobiusClear_pair n hn c, map_mul, aeval_X] using
    eval_clear (mobiusPair_degree c n).1 x s hs

/-- The first member of the polynomial pair controls all complex zeros of the
original pencil via the real Möbius transformation. -/
theorem pencil_splits_of_mobiusPair {n : ℕ} (hn : 0 < n) (c : ℝ)
    (hs : (mobiusPair c n).1.Splits) : (pencil n c).Splits := by
  apply Splits.of_splits_map_of_injective (i := Complex.ofRealHom)
    Complex.ofReal_injective (IsAlgClosed.splits _)
  intro z hz
  have root := (isRoot_of_mem_roots hz : ((pencil n c).map Complex.ofRealHom).eval z = 0)
  have hr : aeval z (pencil n c) = 0 := by
    change ((pencil n c).map Complex.ofRealHom).eval z = 0 at root
    rw [eval_map] at root
    exact root
  by_contra hbad
  have hi : z.im ≠ 0 := by
    intro he
    exact hbad ⟨z.re, Complex.ext rfl (by simpa using he.symm)⟩
  have onez : 1-z ≠ 0 := by
    intro h
    exact hi (sub_eq_zero.mp h ▸ rfl)
  let s := (1-z)⁻¹
  have hv := eval_clear (mobiusPair_degree c n).1 z s (mul_inv_cancel₀ onez)
  rw [mobiusClear_pair n hn c, map_mul, aeval_X, hr, mul_zero] at hv
  have hroot := (mul_eq_zero.mp hv.symm).resolve_left (pow_ne_zero _ onez)
  have hne : (mobiusPair c n).1 ≠ 0 := by
    intro he
    have e := mobiusClear_pair n hn c
    simp [he, mobiusClear] at e
    have pp := pencil_at_one_pos n hn c
    simp [e] at pp
  have hsv : (mobiusPair c n).1.eval₂ Complex.ofRealHom s = 0 := hroot
  obtain ⟨r, he⟩ := hs.mem_range_of_isRoot hne
    (show ((mobiusPair c n).1.map Complex.ofRealHom).IsRoot s by rw [IsRoot, eval_map]; exact hsv)
  have hsim : s.im = 0 := he ▸ Complex.ofReal_im r
  simp [s, Complex.inv_im, Complex.sub_im, div_eq_zero_iff, onez, hi] at hsim

end GLZ
