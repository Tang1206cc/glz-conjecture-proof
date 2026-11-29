module

public import GLZ.Checkpoints.Row372
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row373 : List (List ℤ) := glz_next_row% 372 from row372

glz_check_next 372 from row372 as row373

theorem clipped373 : Rows.clipped 373 = row373 :=
  (congrArg (Rows.clippedNext 372) clipped372).trans nextRow373

end GLZ.CompactRows
