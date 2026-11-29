module

public import GLZ.Checkpoints.Row274
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row275 : List (List ℤ) := glz_next_row% 274 from row274

glz_check_next 274 from row274 as row275

theorem clipped275 : Rows.clipped 275 = row275 :=
  (congrArg (Rows.clippedNext 274) clipped274).trans nextRow275

end GLZ.CompactRows
