module

public import GLZ.Checkpoints.Row333
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row334 : List (List ℤ) := glz_next_row% 333 from row333

glz_check_next 333 from row333 as row334

theorem clipped334 : Rows.clipped 334 = row334 :=
  (congrArg (Rows.clippedNext 333) clipped333).trans nextRow334

end GLZ.CompactRows
