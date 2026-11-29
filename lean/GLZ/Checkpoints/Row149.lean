module

public import GLZ.Checkpoints.Row148
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row149 : List (List ℤ) := glz_next_row% 148 from row148

glz_check_next 148 from row148 as row149

theorem clipped149 : Rows.clipped 149 = row149 :=
  (congrArg (Rows.clippedNext 148) clipped148).trans nextRow149

end GLZ.CompactRows
