module

public import GLZ.Checkpoints.Row139
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row140 : List (List ℤ) := glz_next_row% 139 from row139

glz_check_next 139 from row139 as row140

theorem clipped140 : Rows.clipped 140 = row140 :=
  (congrArg (Rows.clippedNext 139) clipped139).trans nextRow140

end GLZ.CompactRows
