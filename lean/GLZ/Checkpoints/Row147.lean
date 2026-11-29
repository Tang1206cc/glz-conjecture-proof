module

public import GLZ.Checkpoints.Row146
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row147 : List (List ℤ) := glz_next_row% 146 from row146

glz_check_next 146 from row146 as row147

theorem clipped147 : Rows.clipped 147 = row147 :=
  (congrArg (Rows.clippedNext 146) clipped146).trans nextRow147

end GLZ.CompactRows
