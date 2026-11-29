module

public import GLZ.Checkpoints.Row366
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row367 : List (List ℤ) := glz_next_row% 366 from row366

glz_check_next 366 from row366 as row367

theorem clipped367 : Rows.clipped 367 = row367 :=
  (congrArg (Rows.clippedNext 366) clipped366).trans nextRow367

end GLZ.CompactRows
