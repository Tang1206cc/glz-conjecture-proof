module

public import GLZ.Checkpoints.Row380
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row381 : List (List ℤ) := glz_next_row% 380 from row380

glz_check_next 380 from row380 as row381

theorem clipped381 : Rows.clipped 381 = row381 :=
  (congrArg (Rows.clippedNext 380) clipped380).trans nextRow381

end GLZ.CompactRows
