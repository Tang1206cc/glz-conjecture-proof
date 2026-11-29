module

public import GLZ.Checkpoints.Row363
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row364 : List (List ℤ) := glz_next_row% 363 from row363

glz_check_next 363 from row363 as row364

theorem clipped364 : Rows.clipped 364 = row364 :=
  (congrArg (Rows.clippedNext 363) clipped363).trans nextRow364

end GLZ.CompactRows
