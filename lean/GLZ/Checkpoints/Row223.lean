module

public import GLZ.Checkpoints.Row222
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row223 : List (List ℤ) := glz_next_row% 222 from row222

glz_check_next 222 from row222 as row223

theorem clipped223 : Rows.clipped 223 = row223 :=
  (congrArg (Rows.clippedNext 222) clipped222).trans nextRow223

end GLZ.CompactRows
