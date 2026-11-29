module

public import GLZ.Checkpoints.Row210
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row211 : List (List ℤ) := glz_next_row% 210 from row210

glz_check_next 210 from row210 as row211

theorem clipped211 : Rows.clipped 211 = row211 :=
  (congrArg (Rows.clippedNext 210) clipped210).trans nextRow211

end GLZ.CompactRows
