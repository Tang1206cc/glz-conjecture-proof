module

public import GLZ.Checkpoints.Row266
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row267 : List (List ℤ) := glz_next_row% 266 from row266

glz_check_next 266 from row266 as row267

theorem clipped267 : Rows.clipped 267 = row267 :=
  (congrArg (Rows.clippedNext 266) clipped266).trans nextRow267

end GLZ.CompactRows
