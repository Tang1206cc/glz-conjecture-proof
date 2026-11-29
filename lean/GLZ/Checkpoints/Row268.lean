module

public import GLZ.Checkpoints.Row267
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row268 : List (List ℤ) := glz_next_row% 267 from row267

glz_check_next 267 from row267 as row268

theorem clipped268 : Rows.clipped 268 = row268 :=
  (congrArg (Rows.clippedNext 267) clipped267).trans nextRow268

end GLZ.CompactRows
