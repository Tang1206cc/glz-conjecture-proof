module

public import GLZ.Checkpoints.Row112
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row113 : List (List ℤ) := glz_next_row% 112 from row112

glz_check_next 112 from row112 as row113

theorem clipped113 : Rows.clipped 113 = row113 :=
  (congrArg (Rows.clippedNext 112) clipped112).trans nextRow113

end GLZ.CompactRows
