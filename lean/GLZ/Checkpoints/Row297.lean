module

public import GLZ.Checkpoints.Row296
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row297 : List (List ℤ) := glz_next_row% 296 from row296

glz_check_next 296 from row296 as row297

theorem clipped297 : Rows.clipped 297 = row297 :=
  (congrArg (Rows.clippedNext 296) clipped296).trans nextRow297

end GLZ.CompactRows
