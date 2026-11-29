module

public import GLZ.Checkpoints.Row262
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row263 : List (List ℤ) := glz_next_row% 262 from row262

glz_check_next 262 from row262 as row263

theorem clipped263 : Rows.clipped 263 = row263 :=
  (congrArg (Rows.clippedNext 262) clipped262).trans nextRow263

end GLZ.CompactRows
