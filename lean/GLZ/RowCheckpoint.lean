module

public import GLZ.Arithmetic

/-! Coefficient checkpoints allow an order to reuse already checked predecessors. -/

@[expose] public section

namespace GLZ.Rows

def unpack (width : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n+1, word => (Int.ofNat (word % (2^width))) :: unpack width n (word >>> width)

end GLZ.Rows

namespace GLZ.Dyadic

def checkOn (row : List (List ℤ)) (k first : ℕ) (grid : List Point) (masks : List ℕ) : Bool :=
  (List.range (k-first)).all fun j =>
    let i := first+j
    check scale ((row.getD i []).tail) (2*(k-i)+i-1) (select grid (masks.getD j 0))

theorem orderCheck_of_checkpoint {k first : ℕ} {row : List (List ℤ)} {g : List Point} {m : List ℕ}
    (hrow : Rows.table k = row) (hc : checkOn row k first g m) : orderCheck k first g m := by
  subst row
  exact hc

end GLZ.Dyadic
