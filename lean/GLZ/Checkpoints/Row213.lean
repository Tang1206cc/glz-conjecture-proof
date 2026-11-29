module

public import GLZ.Checkpoints.Row212
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row213 : List (List ℤ) := glz_next_row% 212 from row212

glz_check_next 212 from row212 as row213

theorem clipped213 : Rows.clipped 213 = row213 :=
  (congrArg (Rows.clippedNext 212) clipped212).trans nextRow213

end GLZ.CompactRows
