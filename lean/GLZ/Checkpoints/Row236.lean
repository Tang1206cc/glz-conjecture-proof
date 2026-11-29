module

public import GLZ.Checkpoints.Row235
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row236 : List (List ℤ) := glz_next_row% 235 from row235

glz_check_next 235 from row235 as row236

theorem clipped236 : Rows.clipped 236 = row236 :=
  (congrArg (Rows.clippedNext 235) clipped235).trans nextRow236

end GLZ.CompactRows
