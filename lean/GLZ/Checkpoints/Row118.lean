module

public import GLZ.Checkpoints.Row117
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row118 : List (List ℤ) := glz_next_row% 117 from row117

glz_check_next 117 from row117 as row118

theorem clipped118 : Rows.clipped 118 = row118 :=
  (congrArg (Rows.clippedNext 117) clipped117).trans nextRow118

end GLZ.CompactRows
