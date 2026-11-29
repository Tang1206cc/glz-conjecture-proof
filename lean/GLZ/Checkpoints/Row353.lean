module

public import GLZ.Checkpoints.Row352
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row353 : List (List ℤ) := glz_next_row% 352 from row352

glz_check_next 352 from row352 as row353

theorem clipped353 : Rows.clipped 353 = row353 :=
  (congrArg (Rows.clippedNext 352) clipped352).trans nextRow353

end GLZ.CompactRows
