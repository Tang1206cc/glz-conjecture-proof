module

public import GLZ.Checkpoints.Row388
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row389 : List (List ℤ) := glz_next_row% 388 from row388

glz_check_next 388 from row388 as row389

theorem clipped389 : Rows.clipped 389 = row389 :=
  (congrArg (Rows.clippedNext 388) clipped388).trans nextRow389

end GLZ.CompactRows
