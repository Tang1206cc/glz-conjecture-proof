module

public import GLZ.Checkpoints.Row284
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row285 : List (List ℤ) := glz_next_row% 284 from row284

glz_check_next 284 from row284 as row285

theorem clipped285 : Rows.clipped 285 = row285 :=
  (congrArg (Rows.clippedNext 284) clipped284).trans nextRow285

end GLZ.CompactRows
