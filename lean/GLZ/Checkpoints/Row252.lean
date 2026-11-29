module

public import GLZ.Checkpoints.Row251
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row252 : List (List ℤ) := glz_next_row% 251 from row251

glz_check_next 251 from row251 as row252

theorem clipped252 : Rows.clipped 252 = row252 :=
  (congrArg (Rows.clippedNext 251) clipped251).trans nextRow252

end GLZ.CompactRows
