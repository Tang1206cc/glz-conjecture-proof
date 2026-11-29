module

public import GLZ.FiniteBand

@[expose] public section

namespace GLZ.Checked

/-- Completed orders above 32 in the part of the finite triangle used by the theorem. -/
def Through (K : ℕ) : Prop :=
  ∀ k i, 32 < k → k ≤ K → 0 < i → i < k → 2*k-i < 400 → ModularNumbers.ColumnCertificate k i

theorem start : Through 32 := by intro k i hk h; omega

theorem advance {k : ℕ} (p : Through k)
    (q : ModularNumbers.Band (k+1) (max 1 (2*(k+1)-399)) (k+1)) : Through (k+1) := by
  intro m i lo hi ip im hN
  by_cases h : m ≤ k
  · exact p m i lo h ip im hN
  · have eq : m = k+1 := by omega
    subst m
    exact q i (by omega) im

end GLZ.Checked
