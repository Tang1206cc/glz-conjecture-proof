module

public import GLZ.Checkpoints.Row335
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row336 : List (List ℤ) := glz_next_row% 335 from row335

glz_check_next 335 from row335 as row336

theorem clipped336 : Rows.clipped 336 = row336 :=
  (congrArg (Rows.clippedNext 335) clipped335).trans nextRow336

end GLZ.CompactRows
