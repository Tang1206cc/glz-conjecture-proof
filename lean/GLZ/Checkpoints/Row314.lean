module

public import GLZ.Checkpoints.Row313
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row314 : List (List ℤ) := glz_next_row% 313 from row313

glz_check_next 313 from row313 as row314

theorem clipped314 : Rows.clipped 314 = row314 :=
  (congrArg (Rows.clippedNext 313) clipped313).trans nextRow314

end GLZ.CompactRows
