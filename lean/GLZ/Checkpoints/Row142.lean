module

public import GLZ.Checkpoints.Row141
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row142 : List (List ℤ) := glz_next_row% 141 from row141

glz_check_next 141 from row141 as row142

theorem clipped142 : Rows.clipped 142 = row142 :=
  (congrArg (Rows.clippedNext 141) clipped141).trans nextRow142

end GLZ.CompactRows
