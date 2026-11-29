module

public import GLZ.Checkpoints.Row263
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row264 : List (List ℤ) := glz_next_row% 263 from row263

glz_check_next 263 from row263 as row264

theorem clipped264 : Rows.clipped 264 = row264 :=
  (congrArg (Rows.clippedNext 263) clipped263).trans nextRow264

end GLZ.CompactRows
