module

public import GLZ.Checkpoints.Row347
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row348 : List (List ℤ) := glz_next_row% 347 from row347

glz_check_next 347 from row347 as row348

theorem clipped348 : Rows.clipped 348 = row348 :=
  (congrArg (Rows.clippedNext 347) clipped347).trans nextRow348

end GLZ.CompactRows
