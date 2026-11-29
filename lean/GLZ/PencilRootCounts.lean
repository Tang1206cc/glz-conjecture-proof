module

public import GLZ.PositiveSaddleCoverage

/-! The lower bounds in the two disjoint real intervals account for
the full degree once the large-order negative candidates are known. -/

@[expose] public section

namespace GLZ

theorem pencil_complete_root_counts_of_negative_count {N : ℕ} (hN : 400 ≤ N) {c : ℝ} (hc : 0 < c)
    (negative : ∃ neg : Fin (N-1) → ℝ, Function.Injective neg ∧
      ∀ j, neg j < 0 ∧ (pencil N c).eval (neg j) = 0) :
    (pencil N c).Splits ∧ (pencil N c).roots.Nodup ∧
      ((pencil N c).roots.toFinset.filter (· < 0)).card = N-1 ∧
      ((pencil N c).roots.toFinset.filter (PositivePhase.turn c < ·)).card = N/2 := by
  obtain ⟨neg,hn,hneg⟩ := negative
  obtain ⟨pos,hp,hpos⟩ := PositivePhase.positive_roots_beyond_turn hN hc
  have ht : 0 ≤ PositivePhase.turn c := by unfold PositivePhase.turn; positivity
  exact pencil_root_counts_of_candidates (by omega) hc ht neg pos hn hp hneg hpos

end GLZ
