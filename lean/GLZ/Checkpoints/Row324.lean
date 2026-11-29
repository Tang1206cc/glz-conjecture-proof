module

public import GLZ.Checkpoints.Row323
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row324 : List (List ℤ) := glz_next_row% 323 from row323

glz_check_next 323 from row323 as row324

theorem clipped324 : Rows.clipped 324 = row324 :=
  (congrArg (Rows.clippedNext 323) clipped323).trans nextRow324

end GLZ.CompactRows
