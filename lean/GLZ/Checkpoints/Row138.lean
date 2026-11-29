module

public import GLZ.Checkpoints.Row137
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row138 : List (List ℤ) := glz_next_row% 137 from row137

glz_check_next 137 from row137 as row138

theorem clipped138 : Rows.clipped 138 = row138 :=
  (congrArg (Rows.clippedNext 137) clipped137).trans nextRow138

end GLZ.CompactRows
