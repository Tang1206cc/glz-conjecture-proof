module

public import GLZ.GeneratingFunction
public import GLZ.Roots
public import Mathlib.Algebra.Polynomial.Inductions

/-! The diagonal of total degree N and its restrictions to z = c(1-x).
The spectral generating series is identified for every real parameter. -/

@[expose] public section

namespace GLZ

open Polynomial
open scoped PowerSeries

/-- The original numerator after removal of its single initial power of X. -/
noncomputable def reduced (h i : ℕ) : ℤ[X] := (numerator h i).divX

theorem X_mul_reduced (h i : ℕ) (hk : 0 < h+i) :
    X * reduced h i = numerator h i := by
  simpa only [reduced, numerator_coeff_zero, ite_eq_right hk.ne', C_0, add_zero] using X_mul_divX_add (numerator h i)

theorem reduced_shape (h i : ℕ) (hk : 0 < h+i) : Shape (reduced h i) (2*h+i-1) where
  nonneg j := by simpa [reduced] using (numerator_shape h i).nonneg (j+1)
  above j hj := by simpa [reduced] using (numerator_shape h i).above (j+1) (by omega)
  top := by
    simpa [reduced, show 2*h+i-1+1 = 2*h+i by omega] using (numerator_shape h i).top

theorem reduced_constant (h i : ℕ) (hk : 0 < h+i) :
    (reduced h i).coeff 0 = ((h+i).choose i : ℤ) := by
  simpa [reduced] using numerator_coeff_one h i hk

/-- Q_N with the outer polynomial variable marking the retained bars. -/
noncomputable def diagonal (N : ℕ) : Polynomial (ℤ[X]) :=
  ∑ h ∈ Finset.range (N/2+1), monomial h (reduced h (N-2*h))

theorem diagonal_coeff (N h : ℕ) (hh : 2*h ≤ N) :
    (diagonal N).coeff h = reduced h (N-2*h) := by
  classical
  rw [diagonal, finsetSum_coeff, Finset.sum_eq_single h]
  · exact coeff_monomial_same ..
  · intro b _ hb; exact coeff_monomial_of_ne _ hb.symm
  · intro hh'; exact (hh' (Finset.mem_range.mpr (by omega))).elim

/-- The pencil P_{N,c}, with c an arbitrary real number. -/
noncomputable def pencil (N : ℕ) (c : ℝ) : ℝ[X] :=
  (diagonal N).eval₂ (mapRingHom (Int.castRingHom ℝ)) (C c * (1-X))

theorem pencil_eq_sum (N : ℕ) (c : ℝ) : pencil N c =
    ∑ h ∈ Finset.range (N/2+1),
      (reduced h (N-2*h)).map (Int.castRingHom ℝ) * (C c * (1-X))^h := by
  classical
  simp [pencil, diagonal, eval₂_finsetSum, eval₂_monomial]

theorem pencil_at_one (N : ℕ) (c : ℝ) :
    (pencil N c).eval 1 = (reduced 0 N).eval₂ (Int.castRingHom ℝ) 1 := by
  classical
  rw [pencil_eq_sum, eval_finsetSum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem pencil_at_one_pos (N : ℕ) (hN : 0 < N) (c : ℝ) : 0 < (pencil N c).eval 1 := by
  rw [pencil_at_one]
  exact (reduced_shape 0 N (by omega)).eval_pos zero_lt_one

/-- Sum of the original Jacobi–Stirling node series on one diagonal. -/
noncomputable def diagonalSeries (N : ℕ) (c : ℝ) : PowerSeries ℝ :=
  ∑ h ∈ Finset.range (N/2+1), (PowerSeries.C c)^h *
    PowerSeries.map (Int.castRingHom ℝ) (series h (N-2*h))

theorem pencil_generating_function (N : ℕ) (hN : 0 < N) (c : ℝ) :
    (1-PowerSeries.X : PowerSeries ℝ)^(2*N+1) * diagonalSeries N c =
      PowerSeries.X * (pencil N c : PowerSeries ℝ) := by
  classical
  rw [diagonalSeries, pencil_eq_sum, ← coeToPowerSeries.ringHom_apply, map_sum,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have hh' := Finset.mem_range.mp hh
  have hk : 0 < h + (N-2*h) := by omega
  have hp := congrArg (PowerSeries.map (Int.castRingHom ℝ)) (generating_function h (N-2*h))
  simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X] at hp
  rw [← Polynomial.polynomial_map_coe, ← X_mul_reduced _ _ hk, Polynomial.map_mul,
    map_X, Polynomial.coe_mul, Polynomial.coe_X] at hp
  have exp : 2*N+1 = (3*h+2*(N-2*h)+1)+h := by omega
  simp only [coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_C, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, mul_pow]
  rw [exp, pow_add]
  linear_combination (PowerSeries.C c)^h * (1-PowerSeries.X)^h * hp

/-- Zero has multiplicity one over the complex numbers in the original indexing. -/
theorem A_zero_simple (k i : ℕ) (hk : 0 < k) (hi : i ≤ k) :
    ((A k i).map (Int.castRingHom ℂ)).rootMultiplicity 0 = 1 := by
  have he := Polynomial.eq_rootMultiplicity_map (p := A k i) (f := Int.castRingHom ℂ)
    (Int.cast_injective (α := ℂ)) 0
  rw [map_zero] at he
  exact he.symm.trans (zero_simple (k-i) i (by omega))

end GLZ
