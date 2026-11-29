module

public import GLZ.Checkpoints.Row153
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row154 : List (List ℤ) := glz_next_row% 153 from row153

glz_check_next 153 from row153 as row154

theorem clipped154 : Rows.clipped 154 = row154 :=
  (congrArg (Rows.clippedNext 153) clipped153).trans nextRow154

end GLZ.CompactRows
