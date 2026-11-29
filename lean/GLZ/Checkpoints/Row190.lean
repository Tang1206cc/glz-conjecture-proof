module

public import GLZ.Checkpoints.Row189
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row190 : List (List ℤ) := glz_next_row% 189 from row189

glz_check_next 189 from row189 as row190

theorem clipped190 : Rows.clipped 190 = row190 :=
  (congrArg (Rows.clippedNext 189) clipped189).trans nextRow190

end GLZ.CompactRows
