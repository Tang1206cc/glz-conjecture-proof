module

public import GLZ.Checkpoints.Row166
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row167 : List (List ℤ) := glz_next_row% 166 from row166

glz_check_next 166 from row166 as row167

theorem clipped167 : Rows.clipped 167 = row167 :=
  (congrArg (Rows.clippedNext 166) clipped166).trans nextRow167

end GLZ.CompactRows
