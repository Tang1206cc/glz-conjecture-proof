module

public import GLZ.Checkpoints.Row334
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row335 : List (List ℤ) := glz_next_row% 334 from row334

glz_check_next 334 from row334 as row335

theorem clipped335 : Rows.clipped 335 = row335 :=
  (congrArg (Rows.clippedNext 334) clipped334).trans nextRow335

end GLZ.CompactRows
