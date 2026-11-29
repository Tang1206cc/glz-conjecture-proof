module

public import GLZ.Checkpoints.Row207
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row208 : List (List ℤ) := glz_next_row% 207 from row207

glz_check_next 207 from row207 as row208

theorem clipped208 : Rows.clipped 208 = row208 :=
  (congrArg (Rows.clippedNext 207) clipped207).trans nextRow208

end GLZ.CompactRows
