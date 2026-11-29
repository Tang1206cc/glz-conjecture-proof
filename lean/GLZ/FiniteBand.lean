module

public import GLZ.ModularNumbers

@[expose] public section

namespace GLZ.ModularNumbers

def Band (k lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i < hi → ColumnCertificate k i

theorem bandOne {k i : ℕ} (h : ColumnCertificate k i) : Band k i (i+1) := by
  intro j lo hi
  have : j = i := by omega
  simpa only [this] using h

theorem bandJoin {k a b c : ℕ} (h : Band k a b) (g : Band k b c) : Band k a c := by
  intro i lo hi
  by_cases hr : i < b
  · exact h i lo hr
  · exact g i (by omega) hi

end GLZ.ModularNumbers
