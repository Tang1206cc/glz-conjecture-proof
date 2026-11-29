module

public import GLZ.Checkpoints.Row358
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row359 : List (List ℤ) := glz_next_row% 358 from row358

glz_check_next 358 from row358 as row359

theorem clipped359 : Rows.clipped 359 = row359 :=
  (congrArg (Rows.clippedNext 358) clipped358).trans nextRow359

end GLZ.CompactRows
