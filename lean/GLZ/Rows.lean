module

public import GLZ.Arithmetic
public import GLZ.Certificates
public import GLZ.Diagonal

/-! Linear passes over adjacent coefficients implement the numerator recurrence.
The table holds the previous order once and has zeros outside its index range. -/

@[expose] public section

namespace GLZ.Rows

open Polynomial

private theorem stepTail_get (d j n : ℕ) (a : ℤ) (cs : List ℤ) :
    (stepTail d j a cs).getD n 0 =
      ((j+n+1 : ℕ) : ℤ)*(a::cs).getD (n+1) 0 +
        ((d : ℤ)-((j+n : ℕ) : ℤ))*(a::cs).getD n 0 := by
  induction n generalizing j a cs with
  | zero => cases cs <;> simp [stepTail,List.getD_eq_getElem?_getD]
  | succ n ih =>
    cases cs with
    | nil => simp [stepTail,List.getD_eq_getElem?_getD]
    | cons b bs =>
      simpa only [stepTail,List.getD_cons_succ,show j+1+n = j+(n+1) by omega] using ih (j+1) b bs

theorem step_spec (d : ℕ) (cs : List ℤ) : ofCoeffList (step d cs) = eulerStep d (ofCoeffList cs) := by
  cases cs with
  | nil => simp [step,eulerStep]
  | cons a cs =>
    ext j
    cases j with
    | zero => simp [step]
    | succ n =>
      rw [eulerStep_coeff_succ]
      simpa only [step,coeff_ofCoeffList,List.getD_cons_succ,Nat.zero_add,Nat.cast_add_one] using
        stepTail_get d 0 n a cs

private noncomputable def entry (k i : ℕ) : ℤ[X] := if i ≤ k then A k i else 0

private theorem euler_add (d : ℕ) (p q : ℤ[X]) :
    eulerStep d (p+q) = eulerStep d p + eulerStep d q := by simp [eulerStep,mul_add]; ring

private theorem column_spec (k i : ℕ) (hi : i ≤ k+1) {r l : List ℤ}
    (hr : ofCoeffList r = entry k i)
    (hl : ofCoeffList l = if i=0 then 0 else entry k (i-1)) :
    ofCoeffList (column (k+1) i r l) = A (k+1) i := by
  rw [column,step_spec,addLists,ofCoeffList_zipWithAll_add,step_spec,hr,hl]
  cases i with
  | zero =>
    simp only [entry,Nat.zero_le,↓reduceIte,add_zero,A,Nat.sub_zero,numerator,retain]
    congr 1
  | succ i =>
    have hj : i ≤ k := by omega
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_one_sub_one,entry,hj,A]
    by_cases h : i=k
    · subst i
      have hz (d : ℕ) : eulerStep d (0 : ℤ[X]) = 0 := by simp [eulerStep]
      simp only [Nat.not_succ_le_self,↓reduceIte,Nat.sub_self,numerator,deleteBar,hz,zero_add]
      congr 1; omega
    · have hi' : i+1 ≤ k := by omega
      simp only [hi',↓reduceIte]
      obtain ⟨j,hj'⟩ : ∃ j, k=j+i+1 := ⟨k-i-1,by omega⟩
      subst k
      rw [show j+i+1+1-(i+1) = j+1 by omega,show j+i+1-(i+1) = j by omega,
        show j+i+1-i = j+1 by omega,numerator,euler_add,retain,deleteBar]
      congr 1 <;> congr 1 <;> first | omega | (congr 1; omega)

private theorem table_spec (k i : ℕ) : ofCoeffList ((table k).getD i []) = entry k i := by
  induction k generalizing i with
  | zero =>
    cases i <;> simp [table,entry,A,numerator,ofCoeffList_cons,List.getD_eq_getElem?_getD]
  | succ k ih =>
    by_cases ht : i < k+2
    · have hj : i ≤ k+1 := by omega
      simp only [table,next,List.getD_eq_getElem?_getD,List.getElem?_ofFn,ht,↓reduceDIte,
        Option.getD_some,entry,hj,↓reduceIte]
      apply column_spec k i hj (ih i)
      split <;> simp_all
    · have hj : ¬i ≤ k+1 := by omega
      simp [table,next,entry,hj,List.getD_eq_getElem?_getD,ht]

theorem entry_spec {k i : ℕ} (hi : i ≤ k) : ofCoeffList ((table k).getD i []) = A k i := by
  simpa only [entry,hi,↓reduceIte] using table_spec k i

theorem reduced_spec {k i : ℕ} (hi : i ≤ k) :
    ofCoeffList (((table k).getD i []).tail) = reduced (k-i) i := by
  ext j
  rw [reduced,coeff_divX,← show ofCoeffList ((table k).getD i []) = numerator (k-i) i from entry_spec hi]
  simp [List.getD_eq_getElem?_getD,List.getElem?_tail]

end GLZ.Rows
