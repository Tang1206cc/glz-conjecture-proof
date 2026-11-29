module

public import GLZ.Checkpoints.Row275
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row276 : List (List ℤ) := glz_next_row% 275 from row275

glz_check_next 275 from row275 as row276

theorem clipped276 : Rows.clipped 276 = row276 :=
  (congrArg (Rows.clippedNext 275) clipped275).trans nextRow276

end GLZ.CompactRows
