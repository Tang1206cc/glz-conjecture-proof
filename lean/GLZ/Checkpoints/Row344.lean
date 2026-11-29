module

public import GLZ.Checkpoints.Row343
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row344 : List (List ℤ) := glz_next_row% 343 from row343

glz_check_next 343 from row343 as row344

theorem clipped344 : Rows.clipped 344 = row344 :=
  (congrArg (Rows.clippedNext 343) clipped343).trans nextRow344

end GLZ.CompactRows
