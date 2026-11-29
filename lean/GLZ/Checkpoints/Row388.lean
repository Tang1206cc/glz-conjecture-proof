module

public import GLZ.Checkpoints.Row387
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row388 : List (List ℤ) := glz_next_row% 387 from row387

glz_check_next 387 from row387 as row388

theorem clipped388 : Rows.clipped 388 = row388 :=
  (congrArg (Rows.clippedNext 387) clipped387).trans nextRow388

end GLZ.CompactRows
