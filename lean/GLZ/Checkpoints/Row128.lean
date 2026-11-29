module

public import GLZ.Checkpoints.Row127
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row128 : List (List ℤ) := glz_next_row% 127 from row127

glz_check_next 127 from row127 as row128

theorem clipped128 : Rows.clipped 128 = row128 :=
  (congrArg (Rows.clippedNext 127) clipped127).trans nextRow128

end GLZ.CompactRows
