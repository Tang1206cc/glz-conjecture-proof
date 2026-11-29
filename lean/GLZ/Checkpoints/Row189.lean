module

public import GLZ.Checkpoints.Row188
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row189 : List (List ℤ) := glz_next_row% 188 from row188

glz_check_next 188 from row188 as row189

theorem clipped189 : Rows.clipped 189 = row189 :=
  (congrArg (Rows.clippedNext 188) clipped188).trans nextRow189

end GLZ.CompactRows
