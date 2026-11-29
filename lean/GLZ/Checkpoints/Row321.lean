module

public import GLZ.Checkpoints.Row320
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row321 : List (List ℤ) := glz_next_row% 320 from row320

glz_check_next 320 from row320 as row321

theorem clipped321 : Rows.clipped 321 = row321 :=
  (congrArg (Rows.clippedNext 320) clipped320).trans nextRow321

end GLZ.CompactRows
