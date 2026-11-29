module

public import GLZ.Checkpoints.Row359
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row360 : List (List ℤ) := glz_next_row% 359 from row359

glz_check_next 359 from row359 as row360

theorem clipped360 : Rows.clipped 360 = row360 :=
  (congrArg (Rows.clippedNext 359) clipped359).trans nextRow360

end GLZ.CompactRows
