module

public import GLZ.Checkpoints.Row355
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row356 : List (List ℤ) := glz_next_row% 355 from row355

glz_check_next 355 from row355 as row356

theorem clipped356 : Rows.clipped 356 = row356 :=
  (congrArg (Rows.clippedNext 355) clipped355).trans nextRow356

end GLZ.CompactRows
