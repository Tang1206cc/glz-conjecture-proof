module

public import GLZ.Checkpoints.Row245
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row246 : List (List ℤ) := glz_next_row% 245 from row245

glz_check_next 245 from row245 as row246

theorem clipped246 : Rows.clipped 246 = row246 :=
  (congrArg (Rows.clippedNext 245) clipped245).trans nextRow246

end GLZ.CompactRows
