module

public import GLZ.Checkpoints.Row307
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row308 : List (List ℤ) := glz_next_row% 307 from row307

glz_check_next 307 from row307 as row308

theorem clipped308 : Rows.clipped 308 = row308 :=
  (congrArg (Rows.clippedNext 307) clipped307).trans nextRow308

end GLZ.CompactRows
