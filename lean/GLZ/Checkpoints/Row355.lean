module

public import GLZ.Checkpoints.Row354
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row355 : List (List ℤ) := glz_next_row% 354 from row354

glz_check_next 354 from row354 as row355

theorem clipped355 : Rows.clipped 355 = row355 :=
  (congrArg (Rows.clippedNext 354) clipped354).trans nextRow355

end GLZ.CompactRows
