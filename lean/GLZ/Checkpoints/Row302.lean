module

public import GLZ.Checkpoints.Row301
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row302 : List (List ℤ) := glz_next_row% 301 from row301

glz_check_next 301 from row301 as row302

theorem clipped302 : Rows.clipped 302 = row302 :=
  (congrArg (Rows.clippedNext 301) clipped301).trans nextRow302

end GLZ.CompactRows
