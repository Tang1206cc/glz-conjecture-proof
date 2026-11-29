module

public import GLZ.Checkpoints.Row213
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row214 : List (List ℤ) := glz_next_row% 213 from row213

glz_check_next 213 from row213 as row214

theorem clipped214 : Rows.clipped 214 = row214 :=
  (congrArg (Rows.clippedNext 213) clipped213).trans nextRow214

end GLZ.CompactRows
