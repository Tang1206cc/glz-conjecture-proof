module

public import GLZ.Checkpoints.Row181
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row182 : List (List ℤ) := glz_next_row% 181 from row181

glz_check_next 181 from row181 as row182

theorem clipped182 : Rows.clipped 182 = row182 :=
  (congrArg (Rows.clippedNext 181) clipped181).trans nextRow182

end GLZ.CompactRows
