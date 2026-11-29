module

public import GLZ.Checkpoints.Row244
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row245 : List (List ℤ) := glz_next_row% 244 from row244

glz_check_next 244 from row244 as row245

theorem clipped245 : Rows.clipped 245 = row245 :=
  (congrArg (Rows.clippedNext 244) clipped244).trans nextRow245

end GLZ.CompactRows
