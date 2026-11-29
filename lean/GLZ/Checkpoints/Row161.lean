module

public import GLZ.Checkpoints.Row160
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row161 : List (List ℤ) := glz_next_row% 160 from row160

glz_check_next 160 from row160 as row161

theorem clipped161 : Rows.clipped 161 = row161 :=
  (congrArg (Rows.clippedNext 160) clipped160).trans nextRow161

end GLZ.CompactRows
