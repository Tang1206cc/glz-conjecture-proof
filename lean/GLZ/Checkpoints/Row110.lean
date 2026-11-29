module

public import GLZ.Checked.Order109
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row110 : List (List ℤ) := glz_next_row% 109 from GLZ.Checkpoints.row109

glz_check_next 109 from GLZ.Checkpoints.row109 as row110

theorem clipped110 : Rows.clipped 110 = row110 :=
  (congrArg (Rows.clippedNext 109) GLZ.Checkpoints.clipped109).trans nextRow110

end GLZ.CompactRows
