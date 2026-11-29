module

public import GLZ.Checkpoints.Row198
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row199 : List (List ℤ) := glz_next_row% 198 from row198

glz_check_next 198 from row198 as row199

theorem clipped199 : Rows.clipped 199 = row199 :=
  (congrArg (Rows.clippedNext 198) clipped198).trans nextRow199

end GLZ.CompactRows
