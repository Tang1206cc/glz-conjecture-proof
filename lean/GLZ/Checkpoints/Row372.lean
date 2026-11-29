module

public import GLZ.Checkpoints.Row371
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row372 : List (List ℤ) := glz_next_row% 371 from row371

glz_check_next 371 from row371 as row372

theorem clipped372 : Rows.clipped 372 = row372 :=
  (congrArg (Rows.clippedNext 371) clipped371).trans nextRow372

end GLZ.CompactRows
