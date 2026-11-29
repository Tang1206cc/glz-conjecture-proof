module

public import GLZ.Checkpoints.Row311
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row312 : List (List ℤ) := glz_next_row% 311 from row311

glz_check_next 311 from row311 as row312

theorem clipped312 : Rows.clipped 312 = row312 :=
  (congrArg (Rows.clippedNext 311) clipped311).trans nextRow312

end GLZ.CompactRows
