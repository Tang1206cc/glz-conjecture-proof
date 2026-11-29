module

public import GLZ.Checkpoints.Row145
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row146 : List (List ℤ) := glz_next_row% 145 from row145

glz_check_next 145 from row145 as row146

theorem clipped146 : Rows.clipped 146 = row146 :=
  (congrArg (Rows.clippedNext 145) clipped145).trans nextRow146

end GLZ.CompactRows
