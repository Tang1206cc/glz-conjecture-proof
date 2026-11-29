module

public import GLZ.Checkpoints.Row272
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row273 : List (List ℤ) := glz_next_row% 272 from row272

glz_check_next 272 from row272 as row273

theorem clipped273 : Rows.clipped 273 = row273 :=
  (congrArg (Rows.clippedNext 272) clipped272).trans nextRow273

end GLZ.CompactRows
