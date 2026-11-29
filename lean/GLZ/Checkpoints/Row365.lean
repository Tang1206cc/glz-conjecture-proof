module

public import GLZ.Checkpoints.Row364
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row365 : List (List ℤ) := glz_next_row% 364 from row364

glz_check_next 364 from row364 as row365

theorem clipped365 : Rows.clipped 365 = row365 :=
  (congrArg (Rows.clippedNext 364) clipped364).trans nextRow365

end GLZ.CompactRows
