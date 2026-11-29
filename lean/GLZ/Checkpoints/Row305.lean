module

public import GLZ.Checkpoints.Row304
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row305 : List (List ℤ) := glz_next_row% 304 from row304

glz_check_next 304 from row304 as row305

theorem clipped305 : Rows.clipped 305 = row305 :=
  (congrArg (Rows.clippedNext 304) clipped304).trans nextRow305

end GLZ.CompactRows
