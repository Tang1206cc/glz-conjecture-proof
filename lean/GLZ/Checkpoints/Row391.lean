module

public import GLZ.Checkpoints.Row390
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row391 : List (List ℤ) := glz_next_row% 390 from row390

glz_check_next 390 from row390 as row391

theorem clipped391 : Rows.clipped 391 = row391 :=
  (congrArg (Rows.clippedNext 390) clipped390).trans nextRow391

end GLZ.CompactRows
