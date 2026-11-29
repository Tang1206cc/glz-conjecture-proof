module

public import GLZ.Checkpoints.Row297
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row298 : List (List ℤ) := glz_next_row% 297 from row297

glz_check_next 297 from row297 as row298

theorem clipped298 : Rows.clipped 298 = row298 :=
  (congrArg (Rows.clippedNext 297) clipped297).trans nextRow298

end GLZ.CompactRows
