module

public import GLZ.Checkpoints.Row318
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row319 : List (List ℤ) := glz_next_row% 318 from row318

glz_check_next 318 from row318 as row319

theorem clipped319 : Rows.clipped 319 = row319 :=
  (congrArg (Rows.clippedNext 318) clipped318).trans nextRow319

end GLZ.CompactRows
