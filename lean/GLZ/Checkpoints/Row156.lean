module

public import GLZ.Checkpoints.Row155
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row156 : List (List ℤ) := glz_next_row% 155 from row155

glz_check_next 155 from row155 as row156

theorem clipped156 : Rows.clipped 156 = row156 :=
  (congrArg (Rows.clippedNext 155) clipped155).trans nextRow156

end GLZ.CompactRows
