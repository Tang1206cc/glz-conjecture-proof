module

public import GLZ.Checkpoints.Row350
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row351 : List (List ℤ) := glz_next_row% 350 from row350

glz_check_next 350 from row350 as row351

theorem clipped351 : Rows.clipped 351 = row351 :=
  (congrArg (Rows.clippedNext 350) clipped350).trans nextRow351

end GLZ.CompactRows
