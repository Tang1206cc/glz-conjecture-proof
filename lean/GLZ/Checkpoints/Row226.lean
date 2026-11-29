module

public import GLZ.Checkpoints.Row225
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row226 : List (List ℤ) := glz_next_row% 225 from row225

glz_check_next 225 from row225 as row226

theorem clipped226 : Rows.clipped 226 = row226 :=
  (congrArg (Rows.clippedNext 225) clipped225).trans nextRow226

end GLZ.CompactRows
