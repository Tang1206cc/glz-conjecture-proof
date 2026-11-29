module

public import GLZ.Assembly
public import GLZ.FiniteCheck
public import GLZ.Checked.Orders017020
public import GLZ.Checked.Orders021024
public import GLZ.Checked.Orders025028
public import GLZ.Checked.Orders029032

/-! Verified finite coverage in the original indices and the corresponding
reduction of the all-orders theorem. -/

@[expose] public section

namespace GLZ

theorem interior_roots_through_32 {k i : ℕ} (hi : 0 < i) (hik : i < k) (hk : k ≤ 32) :
    RealRooted (A k i) ∧ ((A k i).map (Int.castRingHom ℂ)).roots.Nodup := by
  by_cases h : k ≤ 16
  · exact roots_through_16 k i h hik.le
  have cert : ∃ (g : List Dyadic.Point) (m : List ℕ), Dyadic.orderCheck k (max 1 (2*k-399)) g m = true := by
    by_cases h17 : k ≤ 20
    · exact Checked.orders017020 (by omega) h17
    by_cases h21 : k ≤ 24
    · exact Checked.orders021024 (by omega) h21
    by_cases h25 : k ≤ 28
    · exact Checked.orders025028 (by omega) h25
    exact Checked.orders029032 (by omega) hk
  obtain ⟨g,m,hc⟩ := cert
  exact Dyadic.roots_of_orderCheck hc (by omega) hik

theorem realRooted_through_32 (k i : ℕ) (hk : k ≤ 32) (hi : i ≤ k) : RealRooted (A k i) := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simpa [A] using all_retained k
  rcases lt_or_eq_of_le hi with h | rfl
  · exact (interior_roots_through_32 hpos h hk).1
  · simpa [A] using all_deleted i

theorem conjecture15_of_remaining_32
    (finite : ∀ h i : ℕ, 0 < h → 0 < i → 32 < h+i → 2*h+i < 400 → RealRooted (numerator h i))
    (positive : ∀ N : ℕ, 400 ≤ N → ∀ c : ℝ, 0 < c →
      ∃ (neg : Fin (N-1) → ℝ) (pos : Fin (N/2) → ℝ),
        Function.Injective neg ∧ Function.Injective pos ∧
        (∀ j, neg j < 0 ∧ (pencil N c).eval (neg j) = 0) ∧
        (∀ j, 0 < pos j ∧ (pencil N c).eval (pos j) = 0)) :
    Conjecture15 := by
  apply conjecture15_of_diagonal_bounds _ positive
  intro h i hh hi _ hN
  by_cases hs : h+i ≤ 32
  · simpa [A] using realRooted_through_32 (h+i) i hs (by omega)
  · exact finite h i hh hi (by omega) hN

end GLZ
