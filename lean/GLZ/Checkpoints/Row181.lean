module

public import GLZ.Checkpoints.Row180
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row181 : List (List ℤ) := glz_next_row% 180 from row180

glz_check_next 180 from row180 as row181

theorem clipped181 : Rows.clipped 181 = row181 :=
  (congrArg (Rows.clippedNext 180) clipped180).trans nextRow181

end GLZ.CompactRows
