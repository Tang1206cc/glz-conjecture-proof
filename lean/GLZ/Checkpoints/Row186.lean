module

public import GLZ.Checkpoints.Row185
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row186 : List (List ℤ) := glz_next_row% 185 from row185

glz_check_next 185 from row185 as row186

theorem clipped186 : Rows.clipped 186 = row186 :=
  (congrArg (Rows.clippedNext 185) clipped185).trans nextRow186

end GLZ.CompactRows
