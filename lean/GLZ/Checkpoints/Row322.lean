module

public import GLZ.Checkpoints.Row321
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row322 : List (List ℤ) := glz_next_row% 321 from row321

glz_check_next 321 from row321 as row322

theorem clipped322 : Rows.clipped 322 = row322 :=
  (congrArg (Rows.clippedNext 321) clipped321).trans nextRow322

end GLZ.CompactRows
