module

public import GLZ.Checkpoints.Row331
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row332 : List (List ℤ) := glz_next_row% 331 from row331

glz_check_next 331 from row331 as row332

theorem clipped332 : Rows.clipped 332 = row332 :=
  (congrArg (Rows.clippedNext 331) clipped331).trans nextRow332

end GLZ.CompactRows
