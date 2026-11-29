module

public import GLZ.Checkpoints.Row196
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row197 : List (List ℤ) := glz_next_row% 196 from row196

glz_check_next 196 from row196 as row197

theorem clipped197 : Rows.clipped 197 = row197 :=
  (congrArg (Rows.clippedNext 196) clipped196).trans nextRow197

end GLZ.CompactRows
