module

public import GLZ.Checkpoints.Row234
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row235 : List (List ℤ) := glz_next_row% 234 from row234

glz_check_next 234 from row234 as row235

theorem clipped235 : Rows.clipped 235 = row235 :=
  (congrArg (Rows.clippedNext 234) clipped234).trans nextRow235

end GLZ.CompactRows
