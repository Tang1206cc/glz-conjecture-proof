module

public import GLZ.Checkpoints.Row310
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row311 : List (List ℤ) := glz_next_row% 310 from row310

glz_check_next 310 from row310 as row311

theorem clipped311 : Rows.clipped 311 = row311 :=
  (congrArg (Rows.clippedNext 310) clipped310).trans nextRow311

end GLZ.CompactRows
