module

public import GLZ.Checkpoints.Row118
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row119 : List (List ℤ) := glz_next_row% 118 from row118

glz_check_next 118 from row118 as row119

theorem clipped119 : Rows.clipped 119 = row119 :=
  (congrArg (Rows.clippedNext 118) clipped118).trans nextRow119

end GLZ.CompactRows
