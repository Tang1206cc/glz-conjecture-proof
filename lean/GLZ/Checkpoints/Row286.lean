module

public import GLZ.Checkpoints.Row285
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row286 : List (List ℤ) := glz_next_row% 285 from row285

glz_check_next 285 from row285 as row286

theorem clipped286 : Rows.clipped 286 = row286 :=
  (congrArg (Rows.clippedNext 285) clipped285).trans nextRow286

end GLZ.CompactRows
