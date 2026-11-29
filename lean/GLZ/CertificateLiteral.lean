module

public import GLZ.Arithmetic
public meta import Lean.Elab.Term
meta import Lean.Meta.AppBuilder
meta import GLZ.Arithmetic

/-! Read a proposed row as ordinary list and integer literals during elaboration.
Only the arithmetic checker can prove the resulting proposition. -/

public meta section

namespace GLZ.Dyadic

open Lean Elab Term Meta

private def hexNat (s : String) : Option Nat := do
  guard (!s.isEmpty)
  s.toList.foldlM (init := 0) fun n c => do
    let d := c.toNat
    if '0'.toNat ≤ d && d ≤ '9'.toNat then return 16*n+(d-'0'.toNat)
    if 'a'.toNat ≤ d && d ≤ 'f'.toNat then return 16*n+(d-'a'.toNat+10)
    none

private def proposedRow (data : Term) (k : Nat) : TermElabM (List Point × List Nat) := do
  let .lit (.strVal raw) ← elabTerm data (some (mkConst ``String))
    | throwErrorAt data "Expected a string literal or include_str."
  let lines := (raw.splitOn "\n").toArray
  let some firstRow := lines[0]?.bind (fun s => (s.splitOn " ").head?.bind String.toNat?)
    | throwErrorAt data "Invalid first row header."
  let index := 3*(k-firstRow)
  let lower := max 1 (2*k-399)
  unless lines[index]? == some s!"{k} {lower}" do
    throwErrorAt data "Missing or invalid header for order {k}."
  let some gs := lines[index+1]? | throwErrorAt data "Missing dyadic grid."
  let some ms := lines[index+2]? | throwErrorAt data "Missing selection masks."
  let grid ← (gs.splitOn " ").mapM fun token => do
    let [m,e] := token.splitOn "/" | throwErrorAt data "Invalid dyadic."
    let some m := m.toNat? | throwErrorAt data "Invalid mantissa."
    let some e := e.toNat? | throwErrorAt data "Invalid exponent."
    pure (Point.mk m e)
  let masks ← (ms.splitOn " ").mapM fun token => do
    let some v := hexNat token | throwErrorAt data "Invalid hexadecimal mask."
    pure v
  unless masks.length == k-lower do throwErrorAt data "Invalid number of masks."
  return (grid,masks)

private def pointExpr (p : Point) : Expr :=
  mkApp2 (mkConst ``Point.mk) (mkRawNatLit p.mantissa) (mkRawNatLit p.exponent)

elab "glz_row% " data:term:max " for " order:num : term => do
  let (grid,masks) ← proposedRow data order.getNat
  let g ← mkListLit (mkConst ``Point) (grid.map pointExpr)
  let m ← mkListLit (mkConst ``Nat) (masks.map mkRawNatLit)
  mkAppM ``Prod.mk #[g,m]

/-- Expand only the sorted samples of one column. The kernel checks their order and signs. -/
elab "glz_selected% " data:term:max " for " order:num "," col:num : term => do
  let k := order.getNat
  let i := col.getNat
  let first := max 1 (2*k-399)
  let (grid,masks) ← proposedRow data k
  unless first ≤ i && i < k do throwErrorAt col "Column outside this certificate."
  let xs := select grid (masks.getD (i-first) 0)
  let ts := xs.map fun x => match x with
    | .inner q => mkApp (mkConst ``Sample.inner) (pointExpr q)
    | .outer q => mkApp (mkConst ``Sample.outer) (pointExpr q)
  mkListLit (mkConst ``Sample) ts

end GLZ.Dyadic
