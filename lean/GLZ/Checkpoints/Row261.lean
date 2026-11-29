module

public import GLZ.Checkpoints.Row260
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row261 : List (List ℤ) := glz_next_row% 260 from row260

glz_check_next 260 from row260 as row261

theorem clipped261 : Rows.clipped 261 = row261 :=
  (congrArg (Rows.clippedNext 260) clipped260).trans nextRow261

end GLZ.CompactRows
