module

public import GLZ.Checkpoints.Row114
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row115 : List (List ℤ) := glz_next_row% 114 from row114

glz_check_next 114 from row114 as row115

theorem clipped115 : Rows.clipped 115 = row115 :=
  (congrArg (Rows.clippedNext 114) clipped114).trans nextRow115

end GLZ.CompactRows
