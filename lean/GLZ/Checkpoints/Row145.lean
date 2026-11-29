module

public import GLZ.Checkpoints.Row144
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row145 : List (List ℤ) := glz_next_row% 144 from row144

glz_check_next 144 from row144 as row145

theorem clipped145 : Rows.clipped 145 = row145 :=
  (congrArg (Rows.clippedNext 144) clipped144).trans nextRow145

end GLZ.CompactRows
