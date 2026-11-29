module

public import GLZ.Checkpoints.Row288
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row289 : List (List ℤ) := glz_next_row% 288 from row288

glz_check_next 288 from row288 as row289

theorem clipped289 : Rows.clipped 289 = row289 :=
  (congrArg (Rows.clippedNext 288) clipped288).trans nextRow289

end GLZ.CompactRows
