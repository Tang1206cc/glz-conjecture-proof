module

public import GLZ.Checkpoints.Row223
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row224 : List (List ℤ) := glz_next_row% 223 from row223

glz_check_next 223 from row223 as row224

theorem clipped224 : Rows.clipped 224 = row224 :=
  (congrArg (Rows.clippedNext 223) clipped223).trans nextRow224

end GLZ.CompactRows
