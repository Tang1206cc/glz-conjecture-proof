module

public import GLZ.Checkpoints.Row332
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row333 : List (List ℤ) := glz_next_row% 332 from row332

glz_check_next 332 from row332 as row333

theorem clipped333 : Rows.clipped 333 = row333 :=
  (congrArg (Rows.clippedNext 332) clipped332).trans nextRow333

end GLZ.CompactRows
