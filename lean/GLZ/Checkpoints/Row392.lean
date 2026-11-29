module

public import GLZ.Checkpoints.Row391
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row392 : List (List ℤ) := glz_next_row% 391 from row391

glz_check_next 391 from row391 as row392

theorem clipped392 : Rows.clipped 392 = row392 :=
  (congrArg (Rows.clippedNext 391) clipped391).trans nextRow392

end GLZ.CompactRows
