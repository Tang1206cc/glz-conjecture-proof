module

public import GLZ.Checkpoints.Row348
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row349 : List (List ℤ) := glz_next_row% 348 from row348

glz_check_next 348 from row348 as row349

theorem clipped349 : Rows.clipped 349 = row349 :=
  (congrArg (Rows.clippedNext 348) clipped348).trans nextRow349

end GLZ.CompactRows
