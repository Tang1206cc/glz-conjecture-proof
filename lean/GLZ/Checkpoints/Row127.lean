module

public import GLZ.Checkpoints.Row126
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row127 : List (List ℤ) := glz_next_row% 126 from row126

glz_check_next 126 from row126 as row127

theorem clipped127 : Rows.clipped 127 = row127 :=
  (congrArg (Rows.clippedNext 126) clipped126).trans nextRow127

end GLZ.CompactRows
