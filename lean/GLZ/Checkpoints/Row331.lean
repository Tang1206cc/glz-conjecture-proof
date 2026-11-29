module

public import GLZ.Checkpoints.Row330
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row331 : List (List ℤ) := glz_next_row% 330 from row330

glz_check_next 330 from row330 as row331

theorem clipped331 : Rows.clipped 331 = row331 :=
  (congrArg (Rows.clippedNext 330) clipped330).trans nextRow331

end GLZ.CompactRows
