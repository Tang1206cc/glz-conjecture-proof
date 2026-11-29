module

public import GLZ.Checkpoints.Row315
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row316 : List (List ℤ) := glz_next_row% 315 from row315

glz_check_next 315 from row315 as row316

theorem clipped316 : Rows.clipped 316 = row316 :=
  (congrArg (Rows.clippedNext 315) clipped315).trans nextRow316

end GLZ.CompactRows
