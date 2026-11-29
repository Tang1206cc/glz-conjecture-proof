module

public import GLZ.Checkpoints.Row220
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row221 : List (List ℤ) := glz_next_row% 220 from row220

glz_check_next 220 from row220 as row221

theorem clipped221 : Rows.clipped 221 = row221 :=
  (congrArg (Rows.clippedNext 220) clipped220).trans nextRow221

end GLZ.CompactRows
