module

public import GLZ.Checkpoints.Row361
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row362 : List (List ℤ) := glz_next_row% 361 from row361

glz_check_next 361 from row361 as row362

theorem clipped362 : Rows.clipped 362 = row362 :=
  (congrArg (Rows.clippedNext 361) clipped361).trans nextRow362

end GLZ.CompactRows
