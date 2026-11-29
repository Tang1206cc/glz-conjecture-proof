module

public import GLZ.Checkpoints.Row308
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row309 : List (List ℤ) := glz_next_row% 308 from row308

glz_check_next 308 from row308 as row309

theorem clipped309 : Rows.clipped 309 = row309 :=
  (congrArg (Rows.clippedNext 308) clipped308).trans nextRow309

end GLZ.CompactRows
