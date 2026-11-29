module

public import GLZ.Checkpoints.Row206
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row207 : List (List ℤ) := glz_next_row% 206 from row206

glz_check_next 206 from row206 as row207

theorem clipped207 : Rows.clipped 207 = row207 :=
  (congrArg (Rows.clippedNext 206) clipped206).trans nextRow207

end GLZ.CompactRows
