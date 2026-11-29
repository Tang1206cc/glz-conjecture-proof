module

public import GLZ.Checkpoints.Row219
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row220 : List (List ℤ) := glz_next_row% 219 from row219

glz_check_next 219 from row219 as row220

theorem clipped220 : Rows.clipped 220 = row220 :=
  (congrArg (Rows.clippedNext 219) clipped219).trans nextRow220

end GLZ.CompactRows
