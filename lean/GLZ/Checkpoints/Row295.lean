module

public import GLZ.Checkpoints.Row294
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row295 : List (List ℤ) := glz_next_row% 294 from row294

glz_check_next 294 from row294 as row295

theorem clipped295 : Rows.clipped 295 = row295 :=
  (congrArg (Rows.clippedNext 294) clipped294).trans nextRow295

end GLZ.CompactRows
