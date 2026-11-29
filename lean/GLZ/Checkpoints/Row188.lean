module

public import GLZ.Checkpoints.Row187
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row188 : List (List ℤ) := glz_next_row% 187 from row187

glz_check_next 187 from row187 as row188

theorem clipped188 : Rows.clipped 188 = row188 :=
  (congrArg (Rows.clippedNext 187) clipped187).trans nextRow188

end GLZ.CompactRows
