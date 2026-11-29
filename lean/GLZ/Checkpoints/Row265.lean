module

public import GLZ.Checkpoints.Row264
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row265 : List (List ℤ) := glz_next_row% 264 from row264

glz_check_next 264 from row264 as row265

theorem clipped265 : Rows.clipped 265 = row265 :=
  (congrArg (Rows.clippedNext 264) clipped264).trans nextRow265

end GLZ.CompactRows
