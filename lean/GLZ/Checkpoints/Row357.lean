module

public import GLZ.Checkpoints.Row356
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row357 : List (List ℤ) := glz_next_row% 356 from row356

glz_check_next 356 from row356 as row357

theorem clipped357 : Rows.clipped 357 = row357 :=
  (congrArg (Rows.clippedNext 356) clipped356).trans nextRow357

end GLZ.CompactRows
