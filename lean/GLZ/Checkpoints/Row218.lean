module

public import GLZ.Checkpoints.Row217
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row218 : List (List ℤ) := glz_next_row% 217 from row217

glz_check_next 217 from row217 as row218

theorem clipped218 : Rows.clipped 218 = row218 :=
  (congrArg (Rows.clippedNext 217) clipped217).trans nextRow218

end GLZ.CompactRows
