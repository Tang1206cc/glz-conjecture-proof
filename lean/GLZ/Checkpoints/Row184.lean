module

public import GLZ.Checkpoints.Row183
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row184 : List (List ℤ) := glz_next_row% 183 from row183

glz_check_next 183 from row183 as row184

theorem clipped184 : Rows.clipped 184 = row184 :=
  (congrArg (Rows.clippedNext 183) clipped183).trans nextRow184

end GLZ.CompactRows
