module

public import GLZ.Checkpoints.Row176
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row177 : List (List ℤ) := glz_next_row% 176 from row176

glz_check_next 176 from row176 as row177

theorem clipped177 : Rows.clipped 177 = row177 :=
  (congrArg (Rows.clippedNext 176) clipped176).trans nextRow177

end GLZ.CompactRows
