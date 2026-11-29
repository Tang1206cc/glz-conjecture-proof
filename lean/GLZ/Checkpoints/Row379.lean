module

public import GLZ.Checkpoints.Row378
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row379 : List (List ℤ) := glz_next_row% 378 from row378

glz_check_next 378 from row378 as row379

theorem clipped379 : Rows.clipped 379 = row379 :=
  (congrArg (Rows.clippedNext 378) clipped378).trans nextRow379

end GLZ.CompactRows
