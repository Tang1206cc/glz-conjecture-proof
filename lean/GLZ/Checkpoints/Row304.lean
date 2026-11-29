module

public import GLZ.Checkpoints.Row303
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row304 : List (List ℤ) := glz_next_row% 303 from row303

glz_check_next 303 from row303 as row304

theorem clipped304 : Rows.clipped 304 = row304 :=
  (congrArg (Rows.clippedNext 303) clipped303).trans nextRow304

end GLZ.CompactRows
