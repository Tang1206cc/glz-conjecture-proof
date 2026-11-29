module

public import GLZ.Checkpoints.Row157
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row158 : List (List ℤ) := glz_next_row% 157 from row157

glz_check_next 157 from row157 as row158

theorem clipped158 : Rows.clipped 158 = row158 :=
  (congrArg (Rows.clippedNext 157) clipped157).trans nextRow158

end GLZ.CompactRows
