module

public import GLZ.Checkpoints.Row113
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row114 : List (List ℤ) := glz_next_row% 113 from row113

glz_check_next 113 from row113 as row114

theorem clipped114 : Rows.clipped 114 = row114 :=
  (congrArg (Rows.clippedNext 113) clipped113).trans nextRow114

end GLZ.CompactRows
