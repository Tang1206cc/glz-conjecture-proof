module

public import GLZ.Checkpoints.Row383
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row384 : List (List ℤ) := glz_next_row% 383 from row383

glz_check_next 383 from row383 as row384

theorem clipped384 : Rows.clipped 384 = row384 :=
  (congrArg (Rows.clippedNext 383) clipped383).trans nextRow384

end GLZ.CompactRows
