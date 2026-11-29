module

public import GLZ.Checkpoints.Row136
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row137 : List (List ℤ) := glz_next_row% 136 from row136

glz_check_next 136 from row136 as row137

theorem clipped137 : Rows.clipped 137 = row137 :=
  (congrArg (Rows.clippedNext 136) clipped136).trans nextRow137

end GLZ.CompactRows
