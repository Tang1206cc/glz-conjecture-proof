module

public import GLZ.Checkpoints.Row342
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row343 : List (List ℤ) := glz_next_row% 342 from row342

glz_check_next 342 from row342 as row343

theorem clipped343 : Rows.clipped 343 = row343 :=
  (congrArg (Rows.clippedNext 342) clipped342).trans nextRow343

end GLZ.CompactRows
