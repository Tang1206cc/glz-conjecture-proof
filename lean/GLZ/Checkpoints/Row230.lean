module

public import GLZ.Checkpoints.Row229
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row230 : List (List ℤ) := glz_next_row% 229 from row229

glz_check_next 229 from row229 as row230

theorem clipped230 : Rows.clipped 230 = row230 :=
  (congrArg (Rows.clippedNext 229) clipped229).trans nextRow230

end GLZ.CompactRows
