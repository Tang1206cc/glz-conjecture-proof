module

public import GLZ.Checkpoints.Row172
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row173 : List (List ℤ) := glz_next_row% 172 from row172

glz_check_next 172 from row172 as row173

theorem clipped173 : Rows.clipped 173 = row173 :=
  (congrArg (Rows.clippedNext 172) clipped172).trans nextRow173

end GLZ.CompactRows
