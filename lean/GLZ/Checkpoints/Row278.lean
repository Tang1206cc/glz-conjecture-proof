module

public import GLZ.Checkpoints.Row277
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row278 : List (List ℤ) := glz_next_row% 277 from row277

glz_check_next 277 from row277 as row278

theorem clipped278 : Rows.clipped 278 = row278 :=
  (congrArg (Rows.clippedNext 277) clipped277).trans nextRow278

end GLZ.CompactRows
