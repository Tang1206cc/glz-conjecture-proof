module

public import GLZ.Checkpoints.Row269
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row270 : List (List ℤ) := glz_next_row% 269 from row269

glz_check_next 269 from row269 as row270

theorem clipped270 : Rows.clipped 270 = row270 :=
  (congrArg (Rows.clippedNext 269) clipped269).trans nextRow270

end GLZ.CompactRows
