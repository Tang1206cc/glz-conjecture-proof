module

public import GLZ.Checkpoints.Row168
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row169 : List (List ℤ) := glz_next_row% 168 from row168

glz_check_next 168 from row168 as row169

theorem clipped169 : Rows.clipped 169 = row169 :=
  (congrArg (Rows.clippedNext 168) clipped168).trans nextRow169

end GLZ.CompactRows
