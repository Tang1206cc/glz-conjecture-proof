module

public import GLZ.Checkpoints.Row393
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row394 : List (List ℤ) := glz_next_row% 393 from row393

glz_check_next 393 from row393 as row394

theorem clipped394 : Rows.clipped 394 = row394 :=
  (congrArg (Rows.clippedNext 393) clipped393).trans nextRow394

end GLZ.CompactRows
