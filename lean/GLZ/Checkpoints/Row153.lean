module

public import GLZ.Checkpoints.Row152
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row153 : List (List ℤ) := glz_next_row% 152 from row152

glz_check_next 152 from row152 as row153

theorem clipped153 : Rows.clipped 153 = row153 :=
  (congrArg (Rows.clippedNext 152) clipped152).trans nextRow153

end GLZ.CompactRows
