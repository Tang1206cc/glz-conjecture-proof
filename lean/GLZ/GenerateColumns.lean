module

public import GLZ.FiniteBand
public meta import GLZ.CertificateLiteral
public meta import GLZ.CheckpointLiteral
public meta import Lean.Elab.Command

/-! Generate one separately kernel-checked proof per column, and assemble a
balanced dispatch tree for the whole order. The elaborator only proposes data. -/

public meta section

namespace GLZ.Checked

open Lean Elab Command

private def joinPairs : List Term → CommandElabM (List Term)
  | a :: b :: xs => do
    let joined ← `(GLZ.ModularNumbers.bandJoin $a $b)
    return joined :: (← joinPairs xs)
  | xs => pure xs

elab "glz_check_order " order:num " from " data:term:max " using " checkpoint:term:max : command => do
  let k := order.getNat
  let low := max 1 (2*k-399)
  unless 17 ≤ k && k < 399 do throwErrorAt order "Expected a certified order from 17 to 398."
  let mut proofs : Array Term := #[]
  for i in [low:k] do
    let cell := mkIdent (Name.mkSimple s!"col_{k}_{i}")
    let idx := Syntax.mkNumLit (toString i)
    elabCommand (← `(private theorem $cell : GLZ.ModularNumbers.ColumnCertificate $order $idx :=
      GLZ.ModularNumbers.column_of_checkpoint (cs := glz_column% $order, $idx)
        (xs := glz_selected% $data for $order, $idx) $checkpoint
        (by decide +kernel) (by decide +kernel)))
    proofs := proofs.push (← `(GLZ.ModularNumbers.bandOne $cell))
  let mut tree := proofs.toList
  while tree.length > 1 do tree ← joinPairs tree
  let [result] := tree | throwErrorAt order "Empty certificate range."
  let name := mkIdent (Name.mkSimple s!"order{k}")
  let start := Syntax.mkNumLit (toString low)
  elabCommand (← `(theorem $name : GLZ.ModularNumbers.Band $order $start $order := $result))

end GLZ.Checked
