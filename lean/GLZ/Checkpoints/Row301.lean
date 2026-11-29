module

public import GLZ.Checkpoints.Row300
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row301 : List (List ℤ) := glz_next_row% 300 from row300

glz_check_next 300 from row300 as row301

theorem clipped301 : Rows.clipped 301 = row301 :=
  (congrArg (Rows.clippedNext 300) clipped300).trans nextRow301

end GLZ.CompactRows
