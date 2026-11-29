module

public import GLZ.Checkpoints.Row289
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row290 : List (List ℤ) := glz_next_row% 289 from row289

glz_check_next 289 from row289 as row290

theorem clipped290 : Rows.clipped 290 = row290 :=
  (congrArg (Rows.clippedNext 289) clipped289).trans nextRow290

end GLZ.CompactRows
