module

public import GLZ.Checkpoints.Row175
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row176 : List (List ℤ) := glz_next_row% 175 from row175

glz_check_next 175 from row175 as row176

theorem clipped176 : Rows.clipped 176 = row176 :=
  (congrArg (Rows.clippedNext 175) clipped175).trans nextRow176

end GLZ.CompactRows
