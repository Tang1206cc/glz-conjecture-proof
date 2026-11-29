module

public import GLZ.Checkpoints.Row182
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row183 : List (List ℤ) := glz_next_row% 182 from row182

glz_check_next 182 from row182 as row183

theorem clipped183 : Rows.clipped 183 = row183 :=
  (congrArg (Rows.clippedNext 182) clipped182).trans nextRow183

end GLZ.CompactRows
