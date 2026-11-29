module

public import GLZ.Checkpoints.Row249
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row250 : List (List ℤ) := glz_next_row% 249 from row249

glz_check_next 249 from row249 as row250

theorem clipped250 : Rows.clipped 250 = row250 :=
  (congrArg (Rows.clippedNext 249) clipped249).trans nextRow250

end GLZ.CompactRows
