module

public import GLZ.Checkpoints.Row140
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row141 : List (List ℤ) := glz_next_row% 140 from row140

glz_check_next 140 from row140 as row141

theorem clipped141 : Rows.clipped 141 = row141 :=
  (congrArg (Rows.clippedNext 140) clipped140).trans nextRow141

end GLZ.CompactRows
