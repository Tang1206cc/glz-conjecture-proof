module

public import GLZ.Checkpoints.Row184
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row185 : List (List ℤ) := glz_next_row% 184 from row184

glz_check_next 184 from row184 as row185

theorem clipped185 : Rows.clipped 185 = row185 :=
  (congrArg (Rows.clippedNext 184) clipped184).trans nextRow185

end GLZ.CompactRows
