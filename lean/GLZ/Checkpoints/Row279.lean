module

public import GLZ.Checkpoints.Row278
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row279 : List (List ℤ) := glz_next_row% 278 from row278

glz_check_next 278 from row278 as row279

theorem clipped279 : Rows.clipped 279 = row279 :=
  (congrArg (Rows.clippedNext 278) clipped278).trans nextRow279

end GLZ.CompactRows
