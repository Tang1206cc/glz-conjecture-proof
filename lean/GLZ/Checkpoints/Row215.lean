module

public import GLZ.Checkpoints.Row214
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row215 : List (List ℤ) := glz_next_row% 214 from row214

glz_check_next 214 from row214 as row215

theorem clipped215 : Rows.clipped 215 = row215 :=
  (congrArg (Rows.clippedNext 214) clipped214).trans nextRow215

end GLZ.CompactRows
