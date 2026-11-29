module

public import GLZ.Checkpoints.Row255
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row256 : List (List ℤ) := glz_next_row% 255 from row255

glz_check_next 255 from row255 as row256

theorem clipped256 : Rows.clipped 256 = row256 :=
  (congrArg (Rows.clippedNext 255) clipped255).trans nextRow256

end GLZ.CompactRows
