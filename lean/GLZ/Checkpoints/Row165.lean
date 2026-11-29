module

public import GLZ.Checkpoints.Row164
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row165 : List (List ℤ) := glz_next_row% 164 from row164

glz_check_next 164 from row164 as row165

theorem clipped165 : Rows.clipped 165 = row165 :=
  (congrArg (Rows.clippedNext 164) clipped164).trans nextRow165

end GLZ.CompactRows
