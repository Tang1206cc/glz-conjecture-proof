module

public import GLZ.Checkpoints.Row302
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row303 : List (List ℤ) := glz_next_row% 302 from row302

glz_check_next 302 from row302 as row303

theorem clipped303 : Rows.clipped 303 = row303 :=
  (congrArg (Rows.clippedNext 302) clipped302).trans nextRow303

end GLZ.CompactRows
