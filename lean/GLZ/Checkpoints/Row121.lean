module

public import GLZ.Checkpoints.Row120
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row121 : List (List ℤ) := glz_next_row% 120 from row120

glz_check_next 120 from row120 as row121

theorem clipped121 : Rows.clipped 121 = row121 :=
  (congrArg (Rows.clippedNext 120) clipped120).trans nextRow121

end GLZ.CompactRows
