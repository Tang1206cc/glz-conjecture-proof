module

public import GLZ.Checkpoints.Row357
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row358 : List (List ℤ) := glz_next_row% 357 from row357

glz_check_next 357 from row357 as row358

theorem clipped358 : Rows.clipped 358 = row358 :=
  (congrArg (Rows.clippedNext 357) clipped357).trans nextRow358

end GLZ.CompactRows
