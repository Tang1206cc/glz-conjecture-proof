module

public import GLZ.Checkpoints.Row282
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row283 : List (List ℤ) := glz_next_row% 282 from row282

glz_check_next 282 from row282 as row283

theorem clipped283 : Rows.clipped 283 = row283 :=
  (congrArg (Rows.clippedNext 282) clipped282).trans nextRow283

end GLZ.CompactRows
