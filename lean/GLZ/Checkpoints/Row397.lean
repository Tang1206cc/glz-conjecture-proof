module

public import GLZ.Checkpoints.Row396
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row397 : List (List ℤ) := glz_next_row% 396 from row396

glz_check_next 396 from row396 as row397

theorem clipped397 : Rows.clipped 397 = row397 :=
  (congrArg (Rows.clippedNext 396) clipped396).trans nextRow397

end GLZ.CompactRows
