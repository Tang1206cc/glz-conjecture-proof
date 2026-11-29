module

public import GLZ.Checkpoints.Row215
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row216 : List (List ℤ) := glz_next_row% 215 from row215

glz_check_next 215 from row215 as row216

theorem clipped216 : Rows.clipped 216 = row216 :=
  (congrArg (Rows.clippedNext 215) clipped215).trans nextRow216

end GLZ.CompactRows
