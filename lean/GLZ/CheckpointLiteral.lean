module

public import GLZ.RowCheckpoint
public meta import Lean.Elab.Term
meta import Lean.Meta.AppBuilder
meta import GLZ.Arithmetic

/-! Propose coefficient values as literals. The declaration that consumes a
proposal must independently verify the recurrence before using a checkpoint. -/

public meta section

namespace GLZ.Rows

open Lean Elab Term Meta

private initialize cache : IO.Ref (Option (Nat × List (List Int))) ← IO.mkRef none

private def proposedCoefficients (k : Nat) : IO (List (List Int)) := do
  if let some (n,rows) ← cache.get then
    if n == k then return rows
    if n+1 == k then
      let fresh := GLZ.Rows.next n rows
      cache.set (some (k,fresh))
      return fresh
  let fresh := GLZ.Rows.table k
  cache.set (some (k,fresh))
  return fresh

elab "glz_column% " order:num "," col:num : term => do
  let rows ← proposedCoefficients order.getNat
  let cs := (rows.getD col.getNat []).tail
  mkListLit (Lean.mkConst ``Int) (cs.map mkIntLit)

elab "glz_coefficients% " order:num : term => do
  let k := order.getNat
  let rows ← proposedCoefficients k
  let intTy := Lean.mkConst ``Int
  let intListTy := mkApp (Lean.mkConst ``List [0]) intTy
  let cells ← rows.mapM fun (cs : List Int) => do
    if k < 48 then
      mkListLit intTy (cs.map mkIntLit)
    else
      let width := (cs.foldl (fun (n : Nat) (a : Int) => max n a.natAbs) 0).log2+1
      let bits := cs.foldr (fun (a : Int) (v : Nat) => (v <<< width) + a.toNat) 0
      pure (mkApp3 (Lean.mkConst ``unpack) (mkRawNatLit width) (mkRawNatLit cs.length) (mkRawNatLit bits))
  mkListLit intListTy cells

end GLZ.Rows
