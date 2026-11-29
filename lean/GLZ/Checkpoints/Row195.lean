module

public import GLZ.Checkpoints.Row194
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row195 : List (List ℤ) := glz_next_row% 194 from row194

glz_check_next 194 from row194 as row195

theorem clipped195 : Rows.clipped 195 = row195 :=
  (congrArg (Rows.clippedNext 194) clipped194).trans nextRow195

end GLZ.CompactRows
