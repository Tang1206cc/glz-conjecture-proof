module

public import GLZ.Checkpoints.Row195
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row196 : List (List ℤ) := glz_next_row% 195 from row195

glz_check_next 195 from row195 as row196

theorem clipped196 : Rows.clipped 196 = row196 :=
  (congrArg (Rows.clippedNext 195) clipped195).trans nextRow196

end GLZ.CompactRows
