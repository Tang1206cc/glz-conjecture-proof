module

public import GLZ.RowCheckpoint
public import GLZ.ClippedRows
public meta import Lean.Elab.Term
meta import Lean.Meta.LitValues
meta import Lean.Meta.AppBuilder
meta import GLZ.RowCheckpoint
meta import GLZ.ClippedRows

/-! Read the proposed compact integer literals already present in a checked
predecessor. Only a single native recurrence step is needed to propose the next
row. The separate kernel equality must validate that entire proposal. -/

public meta section

namespace GLZ.Rows

open Lean Elab Term Meta

private def cellsOf (row : Ident) : TermElabM (Array Expr) := do
  let name ← resolveGlobalConstNoOverload row
  let some value := (← getConstInfo name).value? | throwErrorAt row "Expected a row definition."
  let some cells ← getListLit? value | throwErrorAt row "Expected a list of column literals."
  return cells

private def readCell (cell : Expr) : TermElabM (List Int) := do
  if cell.isAppOfArity ``unpack 3 then
    let args := cell.getAppArgs
    let some w ← getNatValue? args[0]! | throwError "Malformed packed width."
    let some n ← getNatValue? args[1]! | throwError "Malformed packed length."
    let some v ← getNatValue? args[2]! | throwError "Malformed coefficient word."
    return unpack w n v
  let some cs ← getListLitOf? cell getIntValue? | throwError "Malformed integer coefficient list."
  return cs.toList

private def packedCell (cs : List Int) : Expr :=
  let w := (cs.foldl (fun (n : Nat) (a : Int) => max n a.natAbs) 0).log2+1
  let word := cs.foldr (fun (a : Int) (acc : Nat) => (acc <<< w)+a.toNat) 0
  mkApp3 (Lean.mkConst ``unpack) (mkRawNatLit w) (mkRawNatLit cs.length) (mkRawNatLit word)

elab "glz_next_row% " k:num " from " row:ident : term => do
  let cells ← cellsOf row
  let previous ← cells.toList.mapM readCell
  let proposed := clippedNext k.getNat previous
  let intListTy := mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``Int)
  mkListLit intListTy (proposed.map packedCell)

elab "glz_reduced_from% " row:ident "," i:num : term => do
  let cells ← cellsOf row
  let some cell := cells[i.getNat]? | throwErrorAt i "Column outside the proposed row."
  let cs ← readCell cell
  mkListLit (Lean.mkConst ``Int) (cs.tail.map mkIntLit)

end GLZ.Rows
