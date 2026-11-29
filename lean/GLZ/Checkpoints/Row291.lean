module

public import GLZ.Checkpoints.Row290
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row291 : List (List ℤ) := glz_next_row% 290 from row290

glz_check_next 290 from row290 as row291

theorem clipped291 : Rows.clipped 291 = row291 :=
  (congrArg (Rows.clippedNext 290) clipped290).trans nextRow291

end GLZ.CompactRows
