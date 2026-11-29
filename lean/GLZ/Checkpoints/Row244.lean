module

public import GLZ.Checkpoints.Row243
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row244 : List (List ℤ) := glz_next_row% 243 from row243

glz_check_next 243 from row243 as row244

theorem clipped244 : Rows.clipped 244 = row244 :=
  (congrArg (Rows.clippedNext 243) clipped243).trans nextRow244

end GLZ.CompactRows
