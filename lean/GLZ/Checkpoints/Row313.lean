module

public import GLZ.Checkpoints.Row312
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row313 : List (List ℤ) := glz_next_row% 312 from row312

glz_check_next 312 from row312 as row313

theorem clipped313 : Rows.clipped 313 = row313 :=
  (congrArg (Rows.clippedNext 312) clipped312).trans nextRow313

end GLZ.CompactRows
