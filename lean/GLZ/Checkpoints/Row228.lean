module

public import GLZ.Checkpoints.Row227
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row228 : List (List ℤ) := glz_next_row% 227 from row227

glz_check_next 227 from row227 as row228

theorem clipped228 : Rows.clipped 228 = row228 :=
  (congrArg (Rows.clippedNext 227) clipped227).trans nextRow228

end GLZ.CompactRows
