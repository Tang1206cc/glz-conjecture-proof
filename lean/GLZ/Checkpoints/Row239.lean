module

public import GLZ.Checkpoints.Row238
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row239 : List (List ℤ) := glz_next_row% 238 from row238

glz_check_next 238 from row238 as row239

theorem clipped239 : Rows.clipped 239 = row239 :=
  (congrArg (Rows.clippedNext 238) clipped238).trans nextRow239

end GLZ.CompactRows
