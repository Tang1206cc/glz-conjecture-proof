module

public import GLZ.Checkpoints.Row268
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row269 : List (List ℤ) := glz_next_row% 268 from row268

glz_check_next 268 from row268 as row269

theorem clipped269 : Rows.clipped 269 = row269 :=
  (congrArg (Rows.clippedNext 268) clipped268).trans nextRow269

end GLZ.CompactRows
