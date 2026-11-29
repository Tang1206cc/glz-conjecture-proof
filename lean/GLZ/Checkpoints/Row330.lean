module

public import GLZ.Checkpoints.Row329
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row330 : List (List ℤ) := glz_next_row% 329 from row329

glz_check_next 329 from row329 as row330

theorem clipped330 : Rows.clipped 330 = row330 :=
  (congrArg (Rows.clippedNext 329) clipped329).trans nextRow330

end GLZ.CompactRows
