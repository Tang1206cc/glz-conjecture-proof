module

public import GLZ.Checkpoints.Row291
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row292 : List (List ℤ) := glz_next_row% 291 from row291

glz_check_next 291 from row291 as row292

theorem clipped292 : Rows.clipped 292 = row292 :=
  (congrArg (Rows.clippedNext 291) clipped291).trans nextRow292

end GLZ.CompactRows
