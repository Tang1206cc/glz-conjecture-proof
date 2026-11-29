module

public import GLZ.Checkpoints.Row138
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row139 : List (List ℤ) := glz_next_row% 138 from row138

glz_check_next 138 from row138 as row139

theorem clipped139 : Rows.clipped 139 = row139 :=
  (congrArg (Rows.clippedNext 138) clipped138).trans nextRow139

end GLZ.CompactRows
