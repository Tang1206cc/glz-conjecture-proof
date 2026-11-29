module

public import GLZ.Checkpoints.Row314
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row315 : List (List ℤ) := glz_next_row% 314 from row314

glz_check_next 314 from row314 as row315

theorem clipped315 : Rows.clipped 315 = row315 :=
  (congrArg (Rows.clippedNext 314) clipped314).trans nextRow315

end GLZ.CompactRows
