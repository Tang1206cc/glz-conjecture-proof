module

public import GLZ.Checkpoints.Row327
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row328 : List (List ℤ) := glz_next_row% 327 from row327

glz_check_next 327 from row327 as row328

theorem clipped328 : Rows.clipped 328 = row328 :=
  (congrArg (Rows.clippedNext 327) clipped327).trans nextRow328

end GLZ.CompactRows
