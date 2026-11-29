module

public import GLZ.Checkpoints.Row382
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row383 : List (List ℤ) := glz_next_row% 382 from row382

glz_check_next 382 from row382 as row383

theorem clipped383 : Rows.clipped 383 = row383 :=
  (congrArg (Rows.clippedNext 382) clipped382).trans nextRow383

end GLZ.CompactRows
