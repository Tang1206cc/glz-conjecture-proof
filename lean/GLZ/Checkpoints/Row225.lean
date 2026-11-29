module

public import GLZ.Checkpoints.Row224
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row225 : List (List ℤ) := glz_next_row% 224 from row224

glz_check_next 224 from row224 as row225

theorem clipped225 : Rows.clipped 225 = row225 :=
  (congrArg (Rows.clippedNext 224) clipped224).trans nextRow225

end GLZ.CompactRows
