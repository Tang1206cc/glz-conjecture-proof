module

public import GLZ.Checkpoints.Row218
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row219 : List (List ℤ) := glz_next_row% 218 from row218

glz_check_next 218 from row218 as row219

theorem clipped219 : Rows.clipped 219 = row219 :=
  (congrArg (Rows.clippedNext 218) clipped218).trans nextRow219

end GLZ.CompactRows
