module

public import GLZ.Checkpoints.Row392
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row393 : List (List ℤ) := glz_next_row% 392 from row392

glz_check_next 392 from row392 as row393

theorem clipped393 : Rows.clipped 393 = row393 :=
  (congrArg (Rows.clippedNext 392) clipped392).trans nextRow393

end GLZ.CompactRows
