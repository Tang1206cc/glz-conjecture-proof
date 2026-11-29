module

public import GLZ.Checkpoints.Row326
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row327 : List (List ℤ) := glz_next_row% 326 from row326

glz_check_next 326 from row326 as row327

theorem clipped327 : Rows.clipped 327 = row327 :=
  (congrArg (Rows.clippedNext 326) clipped326).trans nextRow327

end GLZ.CompactRows
