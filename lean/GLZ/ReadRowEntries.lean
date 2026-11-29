module

public import GLZ.RowEntries
public meta import Lean.Elab.Command

/-! Elaborate one arithmetic equality per column and join the resulting
checked bands. The elaborator need only name the two proposed rows. -/

public meta section

namespace GLZ.Rows

open Lean Elab Command

private def joinEntries : List Term → CommandElabM (List Term)
  | a :: b :: xs => do
    let joined ← `(GLZ.Rows.entryJoin $a $b)
    return joined :: (← joinEntries xs)
  | xs => pure xs

elab "glz_check_next " order:num " from " previous:ident " as " row:ident : command => do
  let k := order.getNat
  let mut proofs : Array Term := #[]
  for i in [:k+2] do
    let cell := mkIdent (Name.mkSimple s!"entry_{k+1}_{i}")
    let idx := Syntax.mkNumLit (toString i)
    elabCommand (← `(private theorem $cell : GLZ.Rows.nextEntry $order $previous $idx =
      List.getD $row $idx [] := by decide +kernel))
    proofs := proofs.push (← `(GLZ.Rows.entryOne $cell))
  let mut tree := proofs.toList
  while tree.length > 1 do tree ← joinEntries tree
  let [result] := tree | throwErrorAt order "Empty coefficient row."
  let name := mkIdent (Name.mkSimple s!"nextRow{k+1}")
  elabCommand (← `(theorem $name : GLZ.Rows.clippedNext $order $previous = $row :=
    GLZ.Rows.clippedNext_eq_of_entries (by decide +kernel) $result))

end GLZ.Rows
