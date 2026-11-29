module

public import GLZ.Checkpoints.Row193
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row194 : List (List ℤ) := glz_next_row% 193 from row193

glz_check_next 193 from row193 as row194

theorem clipped194 : Rows.clipped 194 = row194 :=
  (congrArg (Rows.clippedNext 193) clipped193).trans nextRow194

end GLZ.CompactRows
