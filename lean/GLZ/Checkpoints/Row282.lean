module

public import GLZ.Checkpoints.Row281
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row282 : List (List ℤ) := glz_next_row% 281 from row281

glz_check_next 281 from row281 as row282

theorem clipped282 : Rows.clipped 282 = row282 :=
  (congrArg (Rows.clippedNext 281) clipped281).trans nextRow282

end GLZ.CompactRows
