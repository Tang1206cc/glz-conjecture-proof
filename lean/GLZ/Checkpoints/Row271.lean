module

public import GLZ.Checkpoints.Row270
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row271 : List (List ℤ) := glz_next_row% 270 from row270

glz_check_next 270 from row270 as row271

theorem clipped271 : Rows.clipped 271 = row271 :=
  (congrArg (Rows.clippedNext 270) clipped270).trans nextRow271

end GLZ.CompactRows
