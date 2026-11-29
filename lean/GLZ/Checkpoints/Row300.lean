module

public import GLZ.Checkpoints.Row299
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row300 : List (List ℤ) := glz_next_row% 299 from row299

glz_check_next 299 from row299 as row300

theorem clipped300 : Rows.clipped 300 = row300 :=
  (congrArg (Rows.clippedNext 299) clipped299).trans nextRow300

end GLZ.CompactRows
