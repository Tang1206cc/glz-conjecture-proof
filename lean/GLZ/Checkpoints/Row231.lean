module

public import GLZ.Checkpoints.Row230
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row231 : List (List ℤ) := glz_next_row% 230 from row230

glz_check_next 230 from row230 as row231

theorem clipped231 : Rows.clipped 231 = row231 :=
  (congrArg (Rows.clippedNext 230) clipped230).trans nextRow231

end GLZ.CompactRows
