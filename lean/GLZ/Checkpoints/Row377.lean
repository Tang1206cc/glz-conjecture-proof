module

public import GLZ.Checkpoints.Row376
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row377 : List (List ℤ) := glz_next_row% 376 from row376

glz_check_next 376 from row376 as row377

theorem clipped377 : Rows.clipped 377 = row377 :=
  (congrArg (Rows.clippedNext 376) clipped376).trans nextRow377

end GLZ.CompactRows
