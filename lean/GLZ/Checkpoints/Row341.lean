module

public import GLZ.Checkpoints.Row340
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row341 : List (List ℤ) := glz_next_row% 340 from row340

glz_check_next 340 from row340 as row341

theorem clipped341 : Rows.clipped 341 = row341 :=
  (congrArg (Rows.clippedNext 340) clipped340).trans nextRow341

end GLZ.CompactRows
