module

public import GLZ.Checkpoints.Row142
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row143 : List (List ℤ) := glz_next_row% 142 from row142

glz_check_next 142 from row142 as row143

theorem clipped143 : Rows.clipped 143 = row143 :=
  (congrArg (Rows.clippedNext 142) clipped142).trans nextRow143

end GLZ.CompactRows
