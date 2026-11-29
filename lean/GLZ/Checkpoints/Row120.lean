module

public import GLZ.Checkpoints.Row119
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row120 : List (List ℤ) := glz_next_row% 119 from row119

glz_check_next 119 from row119 as row120

theorem clipped120 : Rows.clipped 120 = row120 :=
  (congrArg (Rows.clippedNext 119) clipped119).trans nextRow120

end GLZ.CompactRows
