module

public import GLZ.Checkpoints.Row351
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row352 : List (List ℤ) := glz_next_row% 351 from row351

glz_check_next 351 from row351 as row352

theorem clipped352 : Rows.clipped 352 = row352 :=
  (congrArg (Rows.clippedNext 351) clipped351).trans nextRow352

end GLZ.CompactRows
