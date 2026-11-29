module

public import GLZ.Checkpoints.Row317
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row318 : List (List ℤ) := glz_next_row% 317 from row317

glz_check_next 317 from row317 as row318

theorem clipped318 : Rows.clipped 318 = row318 :=
  (congrArg (Rows.clippedNext 317) clipped317).trans nextRow318

end GLZ.CompactRows
