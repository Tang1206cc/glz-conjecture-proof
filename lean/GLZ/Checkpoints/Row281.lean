module

public import GLZ.Checkpoints.Row280
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row281 : List (List ℤ) := glz_next_row% 280 from row280

glz_check_next 280 from row280 as row281

theorem clipped281 : Rows.clipped 281 = row281 :=
  (congrArg (Rows.clippedNext 280) clipped280).trans nextRow281

end GLZ.CompactRows
