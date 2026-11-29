module

public import GLZ.Checkpoints.Row377
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row378 : List (List ℤ) := glz_next_row% 377 from row377

glz_check_next 377 from row377 as row378

theorem clipped378 : Rows.clipped 378 = row378 :=
  (congrArg (Rows.clippedNext 377) clipped377).trans nextRow378

end GLZ.CompactRows
