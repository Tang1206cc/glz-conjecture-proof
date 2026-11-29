module

public import GLZ.Checkpoints.Row239
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row240 : List (List ℤ) := glz_next_row% 239 from row239

glz_check_next 239 from row239 as row240

theorem clipped240 : Rows.clipped 240 = row240 :=
  (congrArg (Rows.clippedNext 239) clipped239).trans nextRow240

end GLZ.CompactRows
