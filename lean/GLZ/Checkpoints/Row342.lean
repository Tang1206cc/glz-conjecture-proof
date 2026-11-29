module

public import GLZ.Checkpoints.Row341
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row342 : List (List ℤ) := glz_next_row% 341 from row341

glz_check_next 341 from row341 as row342

theorem clipped342 : Rows.clipped 342 = row342 :=
  (congrArg (Rows.clippedNext 341) clipped341).trans nextRow342

end GLZ.CompactRows
