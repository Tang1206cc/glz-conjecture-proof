module

public import GLZ.Checkpoints.Row349
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row350 : List (List ℤ) := glz_next_row% 349 from row349

glz_check_next 349 from row349 as row350

theorem clipped350 : Rows.clipped 350 = row350 :=
  (congrArg (Rows.clippedNext 349) clipped349).trans nextRow350

end GLZ.CompactRows
