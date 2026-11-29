module

public import GLZ.Checkpoints.Row316
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row317 : List (List ℤ) := glz_next_row% 316 from row316

glz_check_next 316 from row316 as row317

theorem clipped317 : Rows.clipped 317 = row317 :=
  (congrArg (Rows.clippedNext 316) clipped316).trans nextRow317

end GLZ.CompactRows
