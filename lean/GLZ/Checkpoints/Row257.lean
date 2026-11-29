module

public import GLZ.Checkpoints.Row256
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row257 : List (List ℤ) := glz_next_row% 256 from row256

glz_check_next 256 from row256 as row257

theorem clipped257 : Rows.clipped 257 = row257 :=
  (congrArg (Rows.clippedNext 256) clipped256).trans nextRow257

end GLZ.CompactRows
