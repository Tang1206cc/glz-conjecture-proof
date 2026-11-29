module

public import GLZ.Checkpoints.Row292
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row293 : List (List ℤ) := glz_next_row% 292 from row292

glz_check_next 292 from row292 as row293

theorem clipped293 : Rows.clipped 293 = row293 :=
  (congrArg (Rows.clippedNext 292) clipped292).trans nextRow293

end GLZ.CompactRows
