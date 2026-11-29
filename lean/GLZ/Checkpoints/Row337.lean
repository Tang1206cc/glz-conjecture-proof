module

public import GLZ.Checkpoints.Row336
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row337 : List (List ℤ) := glz_next_row% 336 from row336

glz_check_next 336 from row336 as row337

theorem clipped337 : Rows.clipped 337 = row337 :=
  (congrArg (Rows.clippedNext 336) clipped336).trans nextRow337

end GLZ.CompactRows
