module

public import GLZ.Checkpoints.Row165
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row166 : List (List ℤ) := glz_next_row% 165 from row165

glz_check_next 165 from row165 as row166

theorem clipped166 : Rows.clipped 166 = row166 :=
  (congrArg (Rows.clippedNext 165) clipped165).trans nextRow166

end GLZ.CompactRows
