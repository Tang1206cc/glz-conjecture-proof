module

public import GLZ.Checkpoints.Row159
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row160 : List (List ℤ) := glz_next_row% 159 from row159

glz_check_next 159 from row159 as row160

theorem clipped160 : Rows.clipped 160 = row160 :=
  (congrArg (Rows.clippedNext 159) clipped159).trans nextRow160

end GLZ.CompactRows
