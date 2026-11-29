module

public import GLZ.Checkpoints.Row295
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row296 : List (List ℤ) := glz_next_row% 295 from row295

glz_check_next 295 from row295 as row296

theorem clipped296 : Rows.clipped 296 = row296 :=
  (congrArg (Rows.clippedNext 295) clipped295).trans nextRow296

end GLZ.CompactRows
