module

public import GLZ.Checkpoints.Row395
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row396 : List (List ℤ) := glz_next_row% 395 from row395

glz_check_next 395 from row395 as row396

theorem clipped396 : Rows.clipped 396 = row396 :=
  (congrArg (Rows.clippedNext 395) clipped395).trans nextRow396

end GLZ.CompactRows
