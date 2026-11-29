module

public import GLZ.Checkpoints.Row122
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row123 : List (List ℤ) := glz_next_row% 122 from row122

glz_check_next 122 from row122 as row123

theorem clipped123 : Rows.clipped 123 = row123 :=
  (congrArg (Rows.clippedNext 122) clipped122).trans nextRow123

end GLZ.CompactRows
