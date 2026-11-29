module

public import GLZ.ClippedRows
public import Mathlib.Data.List.GetD

/-! Reconstruct a checked coefficient row from separately verified entries.
Keeping each kernel reduction local avoids comparing whole packed tables in
one conversion proof. -/

@[expose] public section

namespace GLZ.Rows

def nextEntry (k : ℕ) (prev : List (List ℤ)) (i : ℕ) : List ℤ :=
  if 2*(k+1)-i < 400 then
    column (k+1) i (prev.getD i []) (if i=0 then [] else prev.getD (i-1) [])
  else []

theorem clippedNext_entry (k i : ℕ) (prev : List (List ℤ)) (hi : i < k+2) :
    (clippedNext k prev).getD i [] = nextEntry k prev i := by
  simp only [clippedNext, nextEntry, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi,
    ↓reduceDIte, Option.getD_some]

def EntryBand (k : ℕ) (prev row : List (List ℤ)) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → nextEntry k prev i = row.getD i []

theorem entryOne {k i : ℕ} {prev row : List (List ℤ)}
    (h : nextEntry k prev i = row.getD i []) : EntryBand k prev row i (i+1) := by
  intro j lo hi
  have e : j = i := by omega
  simpa only [e] using h

theorem entryJoin {k a b c : ℕ} {prev row : List (List ℤ)}
    (h : EntryBand k prev row a b) (g : EntryBand k prev row b c) :
    EntryBand k prev row a c := by
  intro i lo hi
  by_cases lt : i < b
  · exact h i lo lt
  · exact g i (by omega) hi

theorem clippedNext_eq_of_entries {k : ℕ} {prev row : List (List ℤ)}
    (hlen : row.length = k+2) (h : EntryBand k prev row 0 (k+2)) :
    clippedNext k prev = row := by
  have length : (clippedNext k prev).length = k+2 := by simp [clippedNext]
  apply List.ext_getElem (length.trans hlen.symm)
  intro i hp hi
  rw [← List.getD_eq_getElem _ [] hp, ← List.getD_eq_getElem _ [] hi,
    clippedNext_entry k i prev (length ▸ hp)]
  exact h i (Nat.zero_le _) (length ▸ hp)

end GLZ.Rows
