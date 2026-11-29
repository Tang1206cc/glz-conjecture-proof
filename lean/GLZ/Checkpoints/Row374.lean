module

public import GLZ.Checkpoints.Row373
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row374 : List (List ℤ) := glz_next_row% 373 from row373

glz_check_next 373 from row373 as row374

theorem clipped374 : Rows.clipped 374 = row374 :=
  (congrArg (Rows.clippedNext 373) clipped373).trans nextRow374

end GLZ.CompactRows
