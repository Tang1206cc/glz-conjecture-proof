module

public import GLZ.Checkpoints.Row368
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row369 : List (List ℤ) := glz_next_row% 368 from row368

glz_check_next 368 from row368 as row369

theorem clipped369 : Rows.clipped 369 = row369 :=
  (congrArg (Rows.clippedNext 368) clipped368).trans nextRow369

end GLZ.CompactRows
