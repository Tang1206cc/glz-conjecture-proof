module

public import GLZ.Checkpoints.Row305
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row306 : List (List ℤ) := glz_next_row% 305 from row305

glz_check_next 305 from row305 as row306

theorem clipped306 : Rows.clipped 306 = row306 :=
  (congrArg (Rows.clippedNext 305) clipped305).trans nextRow306

end GLZ.CompactRows
