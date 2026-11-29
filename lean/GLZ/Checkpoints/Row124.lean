module

public import GLZ.Checkpoints.Row123
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row124 : List (List ℤ) := glz_next_row% 123 from row123

glz_check_next 123 from row123 as row124

theorem clipped124 : Rows.clipped 124 = row124 :=
  (congrArg (Rows.clippedNext 123) clipped123).trans nextRow124

end GLZ.CompactRows
