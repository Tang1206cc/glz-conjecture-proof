module

public import GLZ.Checkpoints.Row369
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row370 : List (List ℤ) := glz_next_row% 369 from row369

glz_check_next 369 from row369 as row370

theorem clipped370 : Rows.clipped 370 = row370 :=
  (congrArg (Rows.clippedNext 369) clipped369).trans nextRow370

end GLZ.CompactRows
