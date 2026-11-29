module

public import GLZ.Checkpoints.Row203
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row204 : List (List ℤ) := glz_next_row% 203 from row203

glz_check_next 203 from row203 as row204

theorem clipped204 : Rows.clipped 204 = row204 :=
  (congrArg (Rows.clippedNext 203) clipped203).trans nextRow204

end GLZ.CompactRows
