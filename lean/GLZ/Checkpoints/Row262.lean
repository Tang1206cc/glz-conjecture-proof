module

public import GLZ.Checkpoints.Row261
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row262 : List (List ℤ) := glz_next_row% 261 from row261

glz_check_next 261 from row261 as row262

theorem clipped262 : Rows.clipped 262 = row262 :=
  (congrArg (Rows.clippedNext 261) clipped261).trans nextRow262

end GLZ.CompactRows
