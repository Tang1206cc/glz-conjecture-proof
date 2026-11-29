module

public import GLZ.Checkpoints.Row240
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row241 : List (List ℤ) := glz_next_row% 240 from row240

glz_check_next 240 from row240 as row241

theorem clipped241 : Rows.clipped 241 = row241 :=
  (congrArg (Rows.clippedNext 240) clipped240).trans nextRow241

end GLZ.CompactRows
