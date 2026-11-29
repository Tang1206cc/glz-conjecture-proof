module

public import GLZ.Checkpoints.Row257
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row258 : List (List ℤ) := glz_next_row% 257 from row257

glz_check_next 257 from row257 as row258

theorem clipped258 : Rows.clipped 258 = row258 :=
  (congrArg (Rows.clippedNext 257) clipped257).trans nextRow258

end GLZ.CompactRows
