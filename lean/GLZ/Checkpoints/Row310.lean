module

public import GLZ.Checkpoints.Row309
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row310 : List (List ℤ) := glz_next_row% 309 from row309

glz_check_next 309 from row309 as row310

theorem clipped310 : Rows.clipped 310 = row310 :=
  (congrArg (Rows.clippedNext 309) clipped309).trans nextRow310

end GLZ.CompactRows
