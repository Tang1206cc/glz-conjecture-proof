module

public import GLZ.Checkpoints.Row116
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row117 : List (List ℤ) := glz_next_row% 116 from row116

glz_check_next 116 from row116 as row117

theorem clipped117 : Rows.clipped 117 = row117 :=
  (congrArg (Rows.clippedNext 116) clipped116).trans nextRow117

end GLZ.CompactRows
