module

public import GLZ.Checkpoints.Row178
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row179 : List (List ℤ) := glz_next_row% 178 from row178

glz_check_next 178 from row178 as row179

theorem clipped179 : Rows.clipped 179 = row179 :=
  (congrArg (Rows.clippedNext 178) clipped178).trans nextRow179

end GLZ.CompactRows
