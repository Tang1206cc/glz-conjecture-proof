module

public import GLZ.Checkpoints.Row258
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row259 : List (List ℤ) := glz_next_row% 258 from row258

glz_check_next 258 from row258 as row259

theorem clipped259 : Rows.clipped 259 = row259 :=
  (congrArg (Rows.clippedNext 258) clipped258).trans nextRow259

end GLZ.CompactRows
