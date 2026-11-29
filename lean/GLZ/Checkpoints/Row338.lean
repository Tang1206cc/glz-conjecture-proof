module

public import GLZ.Checkpoints.Row337
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row338 : List (List ℤ) := glz_next_row% 337 from row337

glz_check_next 337 from row337 as row338

theorem clipped338 : Rows.clipped 338 = row338 :=
  (congrArg (Rows.clippedNext 337) clipped337).trans nextRow338

end GLZ.CompactRows
