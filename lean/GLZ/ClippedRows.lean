module

public import GLZ.ModularNumbers

/-! Store only the part of a coefficient row needed for 2k-i<400. Every
retained entry uses two entries that remain inside the preceding row's range. -/

@[expose] public section

namespace GLZ.Rows

def clippedNext (k : ℕ) (prev : List (List ℤ)) : List (List ℤ) :=
  List.ofFn (n := k+2) fun i =>
    if 2*(k+1)-i.val < 400 then
      column (k+1) i (prev.getD i []) (if i.val=0 then [] else prev.getD (i.val-1) [])
    else []

def clipped : ℕ → List (List ℤ)
  | 0 => [[1]]
  | k+1 => clippedNext k (clipped k)

theorem clipped_eq_small {k : ℕ} (h : 2*k < 400) : clipped k = table k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [clipped,table,ih (by omega)]
    unfold clippedNext next
    apply congrArg List.ofFn
    funext i
    simp only [show 2*(k+1)-i.val < 400 by omega,↓reduceIte]

theorem clipped_entry {k i : ℕ} (hi : i ≤ k) (hN : 2*k-i < 400) :
    (clipped k).getD i [] = (table k).getD i [] := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [clipped,clippedNext,table,next,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
      show i < k+2 by omega,↓reduceDIte,hN,↓reduceIte,Option.getD_some]
    congr 1
    · by_cases hv : i ≤ k
      · exact ih hv (by omega)
      · have hn : (clipped k).length = k+1 := by cases k <;> simp [clipped,clippedNext]
        have hm : (table k).length = k+1 := by cases k <;> simp [table,next]
        simp [List.getElem?_eq_none (by omega : (clipped k).length ≤ i),
          List.getElem?_eq_none (by omega : (table k).length ≤ i)]
    · split
      · rfl
      · exact ih (by omega) (by omega)

end GLZ.Rows

namespace GLZ.ModularNumbers

theorem column_of_clipped {k i : ℕ} {row : List (List ℤ)} {cs : List ℤ} {xs : List Dyadic.Sample}
    (hr : Rows.clipped k = row) (hi : i ≤ k) (hN : 2*k-i < 400) (he : (row.getD i []).tail = cs)
    (hc : check 40 cs (2*(k-i)+i-1) xs = true) : ColumnCertificate k i := by
  refine ⟨xs,?_⟩
  rw [← Rows.clipped_entry hi hN,hr,he]
  exact hc

end GLZ.ModularNumbers
