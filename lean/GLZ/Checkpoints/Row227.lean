module

public import GLZ.Checkpoints.Row226
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row227 : List (List ℤ) := glz_next_row% 226 from row226

glz_check_next 226 from row226 as row227

theorem clipped227 : Rows.clipped 227 = row227 :=
  (congrArg (Rows.clippedNext 226) clipped226).trans nextRow227

end GLZ.CompactRows
