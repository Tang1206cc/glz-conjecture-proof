module

public import GLZ.Checkpoints.Row365
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row366 : List (List ℤ) := glz_next_row% 365 from row365

glz_check_next 365 from row365 as row366

theorem clipped366 : Rows.clipped 366 = row366 :=
  (congrArg (Rows.clippedNext 365) clipped365).trans nextRow366

end GLZ.CompactRows
