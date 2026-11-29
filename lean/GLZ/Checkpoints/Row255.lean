module

public import GLZ.Checkpoints.Row254
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row255 : List (List ℤ) := glz_next_row% 254 from row254

glz_check_next 254 from row254 as row255

theorem clipped255 : Rows.clipped 255 = row255 :=
  (congrArg (Rows.clippedNext 254) clipped254).trans nextRow255

end GLZ.CompactRows
