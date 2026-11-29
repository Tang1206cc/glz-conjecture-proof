module

public import GLZ.Checkpoints.Row173
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row174 : List (List ℤ) := glz_next_row% 173 from row173

glz_check_next 173 from row173 as row174

theorem clipped174 : Rows.clipped 174 = row174 :=
  (congrArg (Rows.clippedNext 173) clipped173).trans nextRow174

end GLZ.CompactRows
