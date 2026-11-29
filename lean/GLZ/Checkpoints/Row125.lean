module

public import GLZ.Checkpoints.Row124
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row125 : List (List ℤ) := glz_next_row% 124 from row124

glz_check_next 124 from row124 as row125

theorem clipped125 : Rows.clipped 125 = row125 :=
  (congrArg (Rows.clippedNext 124) clipped124).trans nextRow125

end GLZ.CompactRows
