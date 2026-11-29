module

public import GLZ.Checkpoints.Row192
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row193 : List (List ℤ) := glz_next_row% 192 from row192

glz_check_next 192 from row192 as row193

theorem clipped193 : Rows.clipped 193 = row193 :=
  (congrArg (Rows.clippedNext 192) clipped192).trans nextRow193

end GLZ.CompactRows
