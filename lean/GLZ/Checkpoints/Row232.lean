module

public import GLZ.Checkpoints.Row231
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row232 : List (List ℤ) := glz_next_row% 231 from row231

glz_check_next 231 from row231 as row232

theorem clipped232 : Rows.clipped 232 = row232 :=
  (congrArg (Rows.clippedNext 231) clipped231).trans nextRow232

end GLZ.CompactRows
