module

public import GLZ.Diagonal

/-! The real spectral parameter recurrence in the ring of formal power series.
Every term is obtained from the original Jacobi–Stirling node recurrence. -/

@[expose] public section

namespace GLZ

open Polynomial
open scoped PowerSeries

noncomputable def eulerSeries (f : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.X * PowerSeries.derivative f

theorem euler_coeff (m : ℕ) (f : PowerSeries ℝ) :
    PowerSeries.coeff m (eulerSeries f) = m * PowerSeries.coeff m f := by
  cases m with
  | zero => simp [eulerSeries]
  | succ m => simp [eulerSeries, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]

private noncomputable def node (N h m : ℕ) : ℝ :=
  if 2*h ≤ N then (PowerSeries.coeff m (series h (N-2*h)) : ℤ) else 0

private theorem step (n h m : ℕ) :
    node (n+2) h (m+1) - node (n+2) h m =
    ((m:ℝ)+1) * node (n+1) h (m+1) +
      (if h = 0 then 0 else ((m:ℝ)+1)^2 * node n (h-1) (m+1)) := by
  by_cases hh : 2*h ≤ n+2
  · have hk : 0 < h+(n+2-2*h) := by omega
    have eq := congrArg (Int.castRingHom ℝ) (node_difference h (n+2-2*h) m hk)
    cases h with
    | zero =>
      simpa [node, show n+2-1 = n+1 by omega] using eq
    | succ h =>
      have hp : 2*h ≤ n := by omega
      have e : n+2-2*(h+1) = n-2*h := by omega
      by_cases hi : 2*(h+1) ≤ n+1
      · have hn : n+2-2*(h+1) ≠ 0 := by omega
        have hj : n+2-2*(h+1)-1 = n+1-2*(h+1) := by omega
        rw [ite_eq_right hn, hj] at eq
        simp [node, hh, hi, hp, e, add_comm] at eq ⊢
        linarith [eq]
      · have hn : n+2-2*(h+1) = 0 := by omega
        have hn' : n-2*h = 0 := by omega
        simpa [node, hh, hp, hi, hn, hn'] using eq
  · have h₁ : ¬2*h ≤ n+1 := by omega
    have h₂ : ¬2*(h-1) ≤ n := by omega
    simp [node, hh, h₁, h₂]

private theorem sum_nodes (N m L : ℕ) (hL : N/2+1 ≤ L) (c : ℝ) :
    PowerSeries.coeff m (diagonalSeries N c) =
      ∑ h ∈ Finset.range L, c^h * node N h m := by
  rw [diagonalSeries, map_sum]
  calc
    _ = ∑ h ∈ Finset.range (N/2+1), c^h * node N h m := by
      apply Finset.sum_congr rfl
      intro h hh
      have hu := Finset.mem_range.mp hh
      rw [← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
      simp only [node, ite_eq_left (show 2*h ≤ N by omega)]
      rfl
    _ = _ := Finset.sum_subset (Finset.range_mono hL) (fun h _ hn => by
      have hu : ¬ h < N/2+1 := by simpa using hn
      simp [node, show ¬ 2*h ≤ N by omega])

private theorem initial_zero (N : ℕ) (hN : 0 < N) (c : ℝ) :
    PowerSeries.coeff 0 (diagonalSeries N c) = 0 := by
  rw [sum_nodes N 0 _ le_rfl]
  apply Finset.sum_eq_zero
  intro h hh
  have hu := Finset.mem_range.mp hh
  simp [node, show 2*h ≤ N by omega, node_zero _ _ (by omega : 0 < h+(N-2*h))]

/-- The order-two differential recurrence, valid for every real c and all
diagonals starting with N=2. -/
theorem diagonalSeries_recurrence (n : ℕ) (c : ℝ) :
    (1-PowerSeries.X : PowerSeries ℝ) * diagonalSeries (n+2) c =
    eulerSeries (diagonalSeries (n+1) c) +
      PowerSeries.C c * eulerSeries (eulerSeries (diagonalSeries n c)) := by
  ext m
  cases m with
  | zero =>
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero, map_add,
      PowerSeries.coeff_C_mul, euler_coeff, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    exact initial_zero (n+2) (by omega) c
  | succ m =>
    let L := n+2
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, map_add,
      PowerSeries.coeff_C_mul, euler_coeff, Nat.cast_succ]
    rw [sum_nodes (n+2) (m+1) (L+1) (by dsimp [L]; omega),
      sum_nodes (n+2) m (L+1) (by dsimp [L]; omega),
      sum_nodes (n+1) (m+1) (L+1) (by dsimp [L]; omega),
      sum_nodes n (m+1) L (by dsimp [L]; omega), ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, step, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true,
        mul_zero, add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem diagonalSeries_one (c : ℝ) :
    (1-PowerSeries.X : PowerSeries ℝ) * diagonalSeries 1 c = eulerSeries (diagonalSeries 0 c) := by
  ext m
  cases m with
  | zero =>
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero, euler_coeff,
      Nat.cast_zero, zero_mul]
    exact initial_zero 1 (by decide) c
  | succ m =>
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, euler_coeff, Nat.cast_succ]
    simp only [sum_nodes 1 (m+1) 1 (by decide), sum_nodes 1 m 1 (by decide),
      sum_nodes 0 (m+1) 1 (by decide), Finset.sum_range_one, pow_zero, one_mul, node]
    simpa using congrArg (Int.castRingHom ℝ) (node_difference 0 1 m (by decide))

end GLZ
