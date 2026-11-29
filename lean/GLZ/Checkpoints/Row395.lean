module

public import GLZ.Checkpoints.Row394
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row395 : List (List ℤ) := glz_next_row% 394 from row394

glz_check_next 394 from row394 as row395

theorem clipped395 : Rows.clipped 395 = row395 :=
  (congrArg (Rows.clippedNext 394) clipped394).trans nextRow395

end GLZ.CompactRows
