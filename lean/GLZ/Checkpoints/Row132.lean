module

public import GLZ.Checkpoints.Row131
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row132 : List (List ℤ) := glz_next_row% 131 from row131

glz_check_next 131 from row131 as row132

theorem clipped132 : Rows.clipped 132 = row132 :=
  (congrArg (Rows.clippedNext 131) clipped131).trans nextRow132

end GLZ.CompactRows
