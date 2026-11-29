module

public import GLZ.Checkpoints.Row259
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row260 : List (List ℤ) := glz_next_row% 259 from row259

glz_check_next 259 from row259 as row260

theorem clipped260 : Rows.clipped 260 = row260 :=
  (congrArg (Rows.clippedNext 259) clipped259).trans nextRow260

end GLZ.CompactRows
