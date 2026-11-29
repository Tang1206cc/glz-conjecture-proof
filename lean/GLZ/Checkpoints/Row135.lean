module

public import GLZ.Checkpoints.Row134
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row135 : List (List ℤ) := glz_next_row% 134 from row134

glz_check_next 134 from row134 as row135

theorem clipped135 : Rows.clipped 135 = row135 :=
  (congrArg (Rows.clippedNext 134) clipped134).trans nextRow135

end GLZ.CompactRows
