module

public import GLZ.Checkpoints.Row279
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row280 : List (List ℤ) := glz_next_row% 279 from row279

glz_check_next 279 from row279 as row280

theorem clipped280 : Rows.clipped 280 = row280 :=
  (congrArg (Rows.clippedNext 279) clipped279).trans nextRow280

end GLZ.CompactRows
