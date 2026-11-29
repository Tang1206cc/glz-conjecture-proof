module

public import GLZ.Checkpoints.Row353
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row354 : List (List ℤ) := glz_next_row% 353 from row353

glz_check_next 353 from row353 as row354

theorem clipped354 : Rows.clipped 354 = row354 :=
  (congrArg (Rows.clippedNext 353) clipped353).trans nextRow354

end GLZ.CompactRows
