module

public import GLZ.Checkpoints.Row384
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row385 : List (List ℤ) := glz_next_row% 384 from row384

glz_check_next 384 from row384 as row385

theorem clipped385 : Rows.clipped 385 = row385 :=
  (congrArg (Rows.clippedNext 384) clipped384).trans nextRow385

end GLZ.CompactRows
