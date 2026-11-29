module

public import GLZ.Checkpoints.Row293
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row294 : List (List ℤ) := glz_next_row% 293 from row293

glz_check_next 293 from row293 as row294

theorem clipped294 : Rows.clipped 294 = row294 :=
  (congrArg (Rows.clippedNext 293) clipped293).trans nextRow294

end GLZ.CompactRows
