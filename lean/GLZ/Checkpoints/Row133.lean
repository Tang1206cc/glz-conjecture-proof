module

public import GLZ.Checkpoints.Row132
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row133 : List (List ℤ) := glz_next_row% 132 from row132

glz_check_next 132 from row132 as row133

theorem clipped133 : Rows.clipped 133 = row133 :=
  (congrArg (Rows.clippedNext 132) clipped132).trans nextRow133

end GLZ.CompactRows
