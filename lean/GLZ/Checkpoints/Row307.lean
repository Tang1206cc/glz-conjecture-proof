module

public import GLZ.Checkpoints.Row306
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row307 : List (List ℤ) := glz_next_row% 306 from row306

glz_check_next 306 from row306 as row307

theorem clipped307 : Rows.clipped 307 = row307 :=
  (congrArg (Rows.clippedNext 306) clipped306).trans nextRow307

end GLZ.CompactRows
