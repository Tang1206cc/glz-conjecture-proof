module

public import GLZ.Checkpoints.Row389
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row390 : List (List ℤ) := glz_next_row% 389 from row389

glz_check_next 389 from row389 as row390

theorem clipped390 : Rows.clipped 390 = row390 :=
  (congrArg (Rows.clippedNext 389) clipped389).trans nextRow390

end GLZ.CompactRows
