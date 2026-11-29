module

public import GLZ.Checkpoints.Row130
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row131 : List (List ℤ) := glz_next_row% 130 from row130

glz_check_next 130 from row130 as row131

theorem clipped131 : Rows.clipped 131 = row131 :=
  (congrArg (Rows.clippedNext 130) clipped130).trans nextRow131

end GLZ.CompactRows
