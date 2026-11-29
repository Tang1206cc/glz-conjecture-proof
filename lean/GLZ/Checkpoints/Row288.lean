module

public import GLZ.Checkpoints.Row287
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row288 : List (List ℤ) := glz_next_row% 287 from row287

glz_check_next 287 from row287 as row288

theorem clipped288 : Rows.clipped 288 = row288 :=
  (congrArg (Rows.clippedNext 287) clipped287).trans nextRow288

end GLZ.CompactRows
