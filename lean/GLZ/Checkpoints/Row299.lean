module

public import GLZ.Checkpoints.Row298
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row299 : List (List ℤ) := glz_next_row% 298 from row298

glz_check_next 298 from row298 as row299

theorem clipped299 : Rows.clipped 299 = row299 :=
  (congrArg (Rows.clippedNext 298) clipped298).trans nextRow299

end GLZ.CompactRows
