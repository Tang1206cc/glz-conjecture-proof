module

public import GLZ.Checkpoints.Row324
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row325 : List (List ℤ) := glz_next_row% 324 from row324

glz_check_next 324 from row324 as row325

theorem clipped325 : Rows.clipped 325 = row325 :=
  (congrArg (Rows.clippedNext 324) clipped324).trans nextRow325

end GLZ.CompactRows
