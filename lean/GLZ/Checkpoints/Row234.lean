module

public import GLZ.Checkpoints.Row233
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row234 : List (List ℤ) := glz_next_row% 233 from row233

glz_check_next 233 from row233 as row234

theorem clipped234 : Rows.clipped 234 = row234 :=
  (congrArg (Rows.clippedNext 233) clipped233).trans nextRow234

end GLZ.CompactRows
