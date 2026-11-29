module

public import GLZ.Checkpoints.Row179
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row180 : List (List ℤ) := glz_next_row% 179 from row179

glz_check_next 179 from row179 as row180

theorem clipped180 : Rows.clipped 180 = row180 :=
  (congrArg (Rows.clippedNext 179) clipped179).trans nextRow180

end GLZ.CompactRows
