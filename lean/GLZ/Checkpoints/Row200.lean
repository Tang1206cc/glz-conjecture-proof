module

public import GLZ.Checkpoints.Row199
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row200 : List (List ℤ) := glz_next_row% 199 from row199

glz_check_next 199 from row199 as row200

theorem clipped200 : Rows.clipped 200 = row200 :=
  (congrArg (Rows.clippedNext 199) clipped199).trans nextRow200

end GLZ.CompactRows
