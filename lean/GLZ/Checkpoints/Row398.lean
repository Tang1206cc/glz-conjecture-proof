module

public import GLZ.Checkpoints.Row397
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row398 : List (List ℤ) := glz_next_row% 397 from row397

glz_check_next 397 from row397 as row398

theorem clipped398 : Rows.clipped 398 = row398 :=
  (congrArg (Rows.clippedNext 397) clipped397).trans nextRow398

end GLZ.CompactRows
