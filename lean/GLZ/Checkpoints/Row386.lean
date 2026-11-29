module

public import GLZ.Checkpoints.Row385
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row386 : List (List ℤ) := glz_next_row% 385 from row385

glz_check_next 385 from row385 as row386

theorem clipped386 : Rows.clipped 386 = row386 :=
  (congrArg (Rows.clippedNext 385) clipped385).trans nextRow386

end GLZ.CompactRows
