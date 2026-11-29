module

public import GLZ.Checkpoints.Row115
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row116 : List (List ℤ) := glz_next_row% 115 from row115

glz_check_next 115 from row115 as row116

theorem clipped116 : Rows.clipped 116 = row116 :=
  (congrArg (Rows.clippedNext 115) clipped115).trans nextRow116

end GLZ.CompactRows
