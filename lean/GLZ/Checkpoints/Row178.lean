module

public import GLZ.Checkpoints.Row177
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row178 : List (List ℤ) := glz_next_row% 177 from row177

glz_check_next 177 from row177 as row178

theorem clipped178 : Rows.clipped 178 = row178 :=
  (congrArg (Rows.clippedNext 177) clipped177).trans nextRow178

end GLZ.CompactRows
