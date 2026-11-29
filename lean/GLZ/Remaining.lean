module

public import GLZ.CurrentRange
public import GLZ.LargeRootCounts

/-! The unconditional large-order root counts reduce Conjecture 15
to the remaining finite interior columns. -/

@[expose] public section

namespace GLZ

theorem conjecture15_of_finite_and_negative_checks
    (finite : ∀ h i : ℕ, 0 < h → 0 < i → checkedThrough < h+i → 2*h+i < 400 →
      RealRooted (numerator h i))
    (negative : ∀ N : ℕ, 400 ≤ N → ∀ c : ℝ, 0 < c →
      ∃ root : Fin (N-1) → ℝ, Function.Injective root ∧
        ∀ j, root j < 0 ∧ (pencil N c).eval (root j) = 0) :
    Conjecture15 := by
  apply conjecture15_of_remaining_checks finite
  intro N hN c hc
  obtain ⟨neg,hn,hneg⟩ := negative N hN c hc
  obtain ⟨pos,hp,hpos⟩ := PositivePhase.positive_roots_beyond_turn hN hc
  have ht : 0 < PositivePhase.turn c := by unfold PositivePhase.turn; positivity
  exact ⟨neg,pos,hn,hp,hneg,fun j => ⟨ht.trans (hpos j).1,(hpos j).2⟩⟩

theorem conjecture15_of_remaining_finite_checks
    (finite : ∀ h i : ℕ, 0 < h → 0 < i → checkedThrough < h+i → 2*h+i < 400 →
      RealRooted (numerator h i)) : Conjecture15 :=
  conjecture15_of_finite_and_negative_checks finite (fun _ hN _ hc => negative_roots_large_order hN hc)

end GLZ
