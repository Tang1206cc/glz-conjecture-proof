module

public import GLZ.Checkpoints.Row171
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row172 : List (List ℤ) := glz_next_row% 171 from row171

glz_check_next 171 from row171 as row172

theorem clipped172 : Rows.clipped 172 = row172 :=
  (congrArg (Rows.clippedNext 171) clipped171).trans nextRow172

end GLZ.CompactRows
