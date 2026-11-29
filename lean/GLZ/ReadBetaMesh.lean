module

public import GLZ.BetaMesh
public meta import Lean.Elab.Term
meta import Lean.Meta.AppBuilder
meta import GLZ.BetaMesh

/-! Read candidate vertices as ordinary integer literals. The resulting
list is only data and earns no certificate until the kernel checks it. -/

public meta section

namespace GLZ.WaveNodes

open Lean Elab Term Meta GLZ.RationalIntervals

private def ratExpr (numer denom : Int) : Expr :=
  mkApp2 (mkConst ``Rat.divInt) (toExpr numer) (toExpr denom)

private def rootIntervalExpr (lo hi : Int) : Expr :=
  mkApp2 (mkConst ``Interval.mk) (ratExpr lo 4398046511104) (ratExpr hi 4398046511104)

private def readVertex (line : String) (g j : Nat) : TermElabM (Nat × Expr) := do
  let [gstr,jstr,tstr,l₀,l₁,r₀,r₁] := line.splitOn " "
    | throwError s!"Invalid Beta vertex data at ({g}, {j})."
  unless gstr.toNat? == some g && jstr.toNat? == some j do
    throwError s!"Misaligned Beta vertex at ({g}, {j})."
  let some t := tstr.toNat? | throwError s!"Invalid time tick."
  let some l₀ := l₀.toInt? | throwError s!"Invalid left lower tick."
  let some l₁ := l₁.toInt? | throwError s!"Invalid left upper tick."
  let some r₀ := r₀.toInt? | throwError s!"Invalid right lower tick."
  let some r₁ := r₁.toInt? | throwError s!"Invalid right upper tick."
  pure (t,mkApp2 (mkConst ``BetaVertex.mk) (rootIntervalExpr l₀ l₁) (rootIntervalExpr r₀ r₁))

elab "glz_beta_mesh% " data:term:max " for " order:num : term => do
  let k := order.getNat
  unless k < 100 do throwErrorAt order "Expected a Beta parameter cell from 0 to 99."
  let .lit (.strVal raw) ← elabTerm data (some (mkConst ``String))
    | throwErrorAt data "Expected a string literal or include_str."
  let lines := (raw.splitOn "\n").toArray
  let n := 351
  let dataAt (g j : Nat) : TermElabM (Nat × Expr) := do
    let some line := lines[g*n+j]? | throwErrorAt data s!"Missing Beta vertex at ({g}, {j})."
    readVertex line g j
  let xs ← (List.range n).mapM fun j => do
    let (t,a) ← dataAt k j
    let (u,b) ← dataAt (k+1) j
    unless t == u do throwErrorAt data "The two vertex rows use different time ticks."
    pure (mkApp3 (mkConst ``BetaNode.mk) (ratExpr t 17179869184) a b)
  let a::rest := xs | throwErrorAt data "Empty Beta time mesh."
  let t ← mkListLit (mkConst ``BetaNode) rest
  mkAppM ``Prod.mk #[a,t]

end GLZ.WaveNodes
