module

public import GLZ.BatchModular
public meta import Lean.Elab.Term
meta import Lean.Meta.LitValues

/-! Group the proposed ordered sample literals by approximate halves.
The kernel validates the same sign checker independently of this shape. -/

public meta section

namespace GLZ.ModularNumbers

open Lean Elab Term Meta

private partial def assemble (samples : Array Expr) (start count : Nat) : Expr :=
  if count = 0 then mkConst ``ProbeBatch.empty
  else if count = 1 then mkApp (mkConst ``ProbeBatch.single) samples[start]!
  else
    let left := count/2
    mkApp2 (mkConst ``ProbeBatch.join) (assemble samples start left) (assemble samples (start+left) (count-left))

elab "glz_batch% " data:term:max : term => do
  let ty := mkApp (mkConst ``List [0]) (mkConst ``GLZ.Dyadic.Sample)
  let value ← elabTermEnsuringType data (some ty) false
  synthesizeSyntheticMVarsNoPostponing
  let value ← whnf value
  let some samples ← getListLit? value | throwErrorAt data "Expected a list of ordered sample literals."
  pure (assemble samples 0 samples.size)

end GLZ.ModularNumbers
