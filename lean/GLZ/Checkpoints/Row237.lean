module

public import GLZ.Checkpoints.Row236
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row237 : List (List ℤ) := glz_next_row% 236 from row236

glz_check_next 236 from row236 as row237

theorem clipped237 : Rows.clipped 237 = row237 :=
  (congrArg (Rows.clippedNext 236) clipped236).trans nextRow237

end GLZ.CompactRows
