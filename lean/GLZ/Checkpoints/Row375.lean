module

public import GLZ.Checkpoints.Row374
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row375 : List (List ℤ) := glz_next_row% 374 from row374

glz_check_next 374 from row374 as row375

theorem clipped375 : Rows.clipped 375 = row375 :=
  (congrArg (Rows.clippedNext 374) clipped374).trans nextRow375

end GLZ.CompactRows
