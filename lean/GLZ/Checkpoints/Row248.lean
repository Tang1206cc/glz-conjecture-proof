module

public import GLZ.Checkpoints.Row247
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row248 : List (List ℤ) := glz_next_row% 247 from row247

glz_check_next 247 from row247 as row248

theorem clipped248 : Rows.clipped 248 = row248 :=
  (congrArg (Rows.clippedNext 247) clipped247).trans nextRow248

end GLZ.CompactRows
