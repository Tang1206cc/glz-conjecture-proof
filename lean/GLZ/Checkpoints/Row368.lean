module

public import GLZ.Checkpoints.Row367
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row368 : List (List ℤ) := glz_next_row% 367 from row367

glz_check_next 367 from row367 as row368

theorem clipped368 : Rows.clipped 368 = row368 :=
  (congrArg (Rows.clippedNext 367) clipped367).trans nextRow368

end GLZ.CompactRows
