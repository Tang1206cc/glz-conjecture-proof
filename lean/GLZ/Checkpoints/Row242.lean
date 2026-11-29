module

public import GLZ.Checkpoints.Row241
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row242 : List (List ℤ) := glz_next_row% 241 from row241

glz_check_next 241 from row241 as row242

theorem clipped242 : Rows.clipped 242 = row242 :=
  (congrArg (Rows.clippedNext 241) clipped241).trans nextRow242

end GLZ.CompactRows
