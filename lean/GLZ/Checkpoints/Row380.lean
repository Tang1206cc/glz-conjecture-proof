module

public import GLZ.Checkpoints.Row379
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row380 : List (List ℤ) := glz_next_row% 379 from row379

glz_check_next 379 from row379 as row380

theorem clipped380 : Rows.clipped 380 = row380 :=
  (congrArg (Rows.clippedNext 379) clipped379).trans nextRow380

end GLZ.CompactRows
