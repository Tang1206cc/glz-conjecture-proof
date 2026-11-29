module

public import GLZ.Checkpoints.Row133
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row134 : List (List ℤ) := glz_next_row% 133 from row133

glz_check_next 133 from row133 as row134

theorem clipped134 : Rows.clipped 134 = row134 :=
  (congrArg (Rows.clippedNext 133) clipped133).trans nextRow134

end GLZ.CompactRows
