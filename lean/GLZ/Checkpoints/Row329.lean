module

public import GLZ.Checkpoints.Row328
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row329 : List (List ℤ) := glz_next_row% 328 from row328

glz_check_next 328 from row328 as row329

theorem clipped329 : Rows.clipped 329 = row329 :=
  (congrArg (Rows.clippedNext 328) clipped328).trans nextRow329

end GLZ.CompactRows
