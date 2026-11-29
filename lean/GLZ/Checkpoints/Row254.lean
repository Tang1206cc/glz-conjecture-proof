module

public import GLZ.Checkpoints.Row253
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row254 : List (List ℤ) := glz_next_row% 253 from row253

glz_check_next 253 from row253 as row254

theorem clipped254 : Rows.clipped 254 = row254 :=
  (congrArg (Rows.clippedNext 253) clipped253).trans nextRow254

end GLZ.CompactRows
