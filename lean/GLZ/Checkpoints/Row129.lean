module

public import GLZ.Checkpoints.Row128
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row129 : List (List ℤ) := glz_next_row% 128 from row128

glz_check_next 128 from row128 as row129

theorem clipped129 : Rows.clipped 129 = row129 :=
  (congrArg (Rows.clippedNext 128) clipped128).trans nextRow129

end GLZ.CompactRows
