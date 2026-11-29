module

public import GLZ.Checkpoints.Row265
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row266 : List (List ℤ) := glz_next_row% 265 from row265

glz_check_next 265 from row265 as row266

theorem clipped266 : Rows.clipped 266 = row266 :=
  (congrArg (Rows.clippedNext 265) clipped265).trans nextRow266

end GLZ.CompactRows
