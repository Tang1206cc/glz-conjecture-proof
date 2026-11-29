module

public import GLZ.Checkpoints.Row216
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row217 : List (List ℤ) := glz_next_row% 216 from row216

glz_check_next 216 from row216 as row217

theorem clipped217 : Rows.clipped 217 = row217 :=
  (congrArg (Rows.clippedNext 216) clipped216).trans nextRow217

end GLZ.CompactRows
