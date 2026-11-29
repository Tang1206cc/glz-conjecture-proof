module

public import GLZ.BetaIntegerMesh
public meta import Lean.Elab.Term
meta import Lean.Meta.AppBuilder
meta import GLZ.BetaIntegerMesh

/-! Decode the existing Beta brackets into kernel literals. The
stationary endpoint ticks are computed here and checked by the theorem. -/

public meta section

namespace GLZ.WaveNodes.BetaInteger

open Lean Elab Term Meta

private def readTickVertex (line : String) (g j : Nat) : TermElabM (Int × Expr) := do
  let [gstr,jstr,tstr,l₀,l₁,r₀,r₁] := line.splitOn " "
    | throwError s!"Invalid Beta vertex data at ({g}, {j})."
  unless gstr.toNat? == some g && jstr.toNat? == some j do
    throwError s!"Misaligned Beta vertex at ({g}, {j})."
  let some t := tstr.toInt? | throwError s!"Invalid time tick."
  let some l := l₀.toInt? | throwError s!"Invalid left lower tick."
  let some L := l₁.toInt? | throwError s!"Invalid left upper tick."
  let some r := r₀.toInt? | throwError s!"Invalid right lower tick."
  let some R := r₁.toInt? | throwError s!"Invalid right upper tick."
  pure (t,mkAppN (mkConst ``VertexTicks.mk) #[toExpr l,toExpr L,toExpr r,toExpr R])

elab "glz_beta_station% " order:num : term => do
  let g : Nat := 71*order.getNat
  let scale : Nat := 2^48
  let d := Nat.sqrt ((10000^2+g^2)*scale^2)
  let numerator := g*scale^2
  let lower : Int := (numerator/(10000*scale+d+1):Nat)
  let upper : Int := (numerator/(10000*scale+d)+1:Nat)
  pure (mkApp2 (mkConst ``StationWindow.mk) (toExpr lower) (toExpr upper))

elab "glz_beta_tick_mesh% " data:term:max " for " order:num : term => do
  let k := order.getNat
  unless k < 100 do throwErrorAt order "Expected a Beta parameter cell from 0 to 99."
  let .lit (.strVal raw) ← elabTerm data (some (mkConst ``String))
    | throwErrorAt data "Expected a string literal or include_str."
  let lines := (raw.splitOn "\n").toArray
  let n := 351
  let dataAt (g j : Nat) : TermElabM (Int × Expr) := do
    let some line := lines[g*n+j]? | throwErrorAt data s!"Missing Beta vertex at ({g}, {j})."
    readTickVertex line g j
  let xs ← (List.range n).mapM fun j => do
    let (t,a) ← dataAt k j
    let (u,b) ← dataAt (k+1) j
    unless t == u do throwErrorAt data "The two vertex rows use different time ticks."
    pure (mkApp3 (mkConst ``TickNode.mk) (toExpr t) a b)
  let a::rest := xs | throwErrorAt data "Empty Beta time mesh."
  let ts ← mkListLit (mkConst ``TickNode) rest
  mkAppM ``Prod.mk #[a,ts]

end GLZ.WaveNodes.BetaInteger
