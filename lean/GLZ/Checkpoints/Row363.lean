module

public import GLZ.Checkpoints.Row362
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row363 : List (List ℤ) := glz_next_row% 362 from row362

glz_check_next 362 from row362 as row363

theorem clipped363 : Rows.clipped 363 = row363 :=
  (congrArg (Rows.clippedNext 362) clipped362).trans nextRow363

end GLZ.CompactRows
