module

public import GLZ.Checkpoints.Row129
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row130 : List (List ℤ) := glz_next_row% 129 from row129

glz_check_next 129 from row129 as row130

theorem clipped130 : Rows.clipped 130 = row130 :=
  (congrArg (Rows.clippedNext 129) clipped129).trans nextRow130

end GLZ.CompactRows
