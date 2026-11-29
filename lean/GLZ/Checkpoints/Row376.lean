module

public import GLZ.Checkpoints.Row375
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row376 : List (List ℤ) := glz_next_row% 375 from row375

glz_check_next 375 from row375 as row376

theorem clipped376 : Rows.clipped 376 = row376 :=
  (congrArg (Rows.clippedNext 375) clipped375).trans nextRow376

end GLZ.CompactRows
