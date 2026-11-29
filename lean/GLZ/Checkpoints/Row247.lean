module

public import GLZ.Checkpoints.Row246
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row247 : List (List ℤ) := glz_next_row% 246 from row246

glz_check_next 246 from row246 as row247

theorem clipped247 : Rows.clipped 247 = row247 :=
  (congrArg (Rows.clippedNext 246) clipped246).trans nextRow247

end GLZ.CompactRows
