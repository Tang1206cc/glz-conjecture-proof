module

public import GLZ.Checkpoints.Row325
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row326 : List (List ℤ) := glz_next_row% 325 from row325

glz_check_next 325 from row325 as row326

theorem clipped326 : Rows.clipped 326 = row326 :=
  (congrArg (Rows.clippedNext 325) clipped325).trans nextRow326

end GLZ.CompactRows
