module

public import GLZ.Checkpoints.Row167
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row168 : List (List ℤ) := glz_next_row% 167 from row167

glz_check_next 167 from row167 as row168

theorem clipped168 : Rows.clipped 168 = row168 :=
  (congrArg (Rows.clippedNext 167) clipped167).trans nextRow168

end GLZ.CompactRows
