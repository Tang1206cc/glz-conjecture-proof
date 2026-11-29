module

public import GLZ.Checkpoints.Row205
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row206 : List (List ℤ) := glz_next_row% 205 from row205

glz_check_next 205 from row205 as row206

theorem clipped206 : Rows.clipped 206 = row206 :=
  (congrArg (Rows.clippedNext 205) clipped205).trans nextRow206

end GLZ.CompactRows
