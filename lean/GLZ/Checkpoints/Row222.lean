module

public import GLZ.Checkpoints.Row221
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row222 : List (List ℤ) := glz_next_row% 221 from row221

glz_check_next 221 from row221 as row222

theorem clipped222 : Rows.clipped 222 = row222 :=
  (congrArg (Rows.clippedNext 221) clipped221).trans nextRow222

end GLZ.CompactRows
