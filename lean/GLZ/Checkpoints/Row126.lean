module

public import GLZ.Checkpoints.Row125
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row126 : List (List ℤ) := glz_next_row% 125 from row125

glz_check_next 125 from row125 as row126

theorem clipped126 : Rows.clipped 126 = row126 :=
  (congrArg (Rows.clippedNext 125) clipped125).trans nextRow126

end GLZ.CompactRows
