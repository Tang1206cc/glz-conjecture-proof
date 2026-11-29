module

public import GLZ.Checkpoints.Row135
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row136 : List (List ℤ) := glz_next_row% 135 from row135

glz_check_next 135 from row135 as row136

theorem clipped136 : Rows.clipped 136 = row136 :=
  (congrArg (Rows.clippedNext 135) clipped135).trans nextRow136

end GLZ.CompactRows
