module

public import GLZ.Checkpoints.Row360
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row361 : List (List ℤ) := glz_next_row% 360 from row360

glz_check_next 360 from row360 as row361

theorem clipped361 : Rows.clipped 361 = row361 :=
  (congrArg (Rows.clippedNext 360) clipped360).trans nextRow361

end GLZ.CompactRows
