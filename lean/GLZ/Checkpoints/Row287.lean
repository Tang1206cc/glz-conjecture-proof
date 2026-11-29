module

public import GLZ.Checkpoints.Row286
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row287 : List (List ℤ) := glz_next_row% 286 from row286

glz_check_next 286 from row286 as row287

theorem clipped287 : Rows.clipped 287 = row287 :=
  (congrArg (Rows.clippedNext 286) clipped286).trans nextRow287

end GLZ.CompactRows
