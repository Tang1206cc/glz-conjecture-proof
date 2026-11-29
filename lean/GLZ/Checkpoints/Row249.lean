module

public import GLZ.Checkpoints.Row248
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row249 : List (List ℤ) := glz_next_row% 248 from row248

glz_check_next 248 from row248 as row249

theorem clipped249 : Rows.clipped 249 = row249 :=
  (congrArg (Rows.clippedNext 248) clipped248).trans nextRow249

end GLZ.CompactRows
