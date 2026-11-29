module

public import GLZ.Checkpoints.Row237
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row238 : List (List ℤ) := glz_next_row% 237 from row237

glz_check_next 237 from row237 as row238

theorem clipped238 : Rows.clipped 238 = row238 :=
  (congrArg (Rows.clippedNext 237) clipped237).trans nextRow238

end GLZ.CompactRows
