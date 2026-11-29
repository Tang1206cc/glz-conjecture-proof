module

public import GLZ.Checkpoints.Row161
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row162 : List (List ℤ) := glz_next_row% 161 from row161

glz_check_next 161 from row161 as row162

theorem clipped162 : Rows.clipped 162 = row162 :=
  (congrArg (Rows.clippedNext 161) clipped161).trans nextRow162

end GLZ.CompactRows
