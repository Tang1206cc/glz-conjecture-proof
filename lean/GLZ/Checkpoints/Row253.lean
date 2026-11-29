module

public import GLZ.Checkpoints.Row252
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row253 : List (List ℤ) := glz_next_row% 252 from row252

glz_check_next 252 from row252 as row253

theorem clipped253 : Rows.clipped 253 = row253 :=
  (congrArg (Rows.clippedNext 252) clipped252).trans nextRow253

end GLZ.CompactRows
