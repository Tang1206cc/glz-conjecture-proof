module

public import GLZ.Checkpoints.Row170
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row171 : List (List ℤ) := glz_next_row% 170 from row170

glz_check_next 170 from row170 as row171

theorem clipped171 : Rows.clipped 171 = row171 :=
  (congrArg (Rows.clippedNext 170) clipped170).trans nextRow171

end GLZ.CompactRows
