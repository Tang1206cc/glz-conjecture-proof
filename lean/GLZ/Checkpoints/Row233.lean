module

public import GLZ.Checkpoints.Row232
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row233 : List (List ℤ) := glz_next_row% 232 from row232

glz_check_next 232 from row232 as row233

theorem clipped233 : Rows.clipped 233 = row233 :=
  (congrArg (Rows.clippedNext 232) clipped232).trans nextRow233

end GLZ.CompactRows
