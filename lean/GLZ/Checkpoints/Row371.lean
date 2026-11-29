module

public import GLZ.Checkpoints.Row370
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row371 : List (List ℤ) := glz_next_row% 370 from row370

glz_check_next 370 from row370 as row371

theorem clipped371 : Rows.clipped 371 = row371 :=
  (congrArg (Rows.clippedNext 370) clipped370).trans nextRow371

end GLZ.CompactRows
