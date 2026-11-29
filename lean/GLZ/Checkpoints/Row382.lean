module

public import GLZ.Checkpoints.Row381
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row382 : List (List ℤ) := glz_next_row% 381 from row381

glz_check_next 381 from row381 as row382

theorem clipped382 : Rows.clipped 382 = row382 :=
  (congrArg (Rows.clippedNext 381) clipped381).trans nextRow382

end GLZ.CompactRows
