module

public import GLZ.Checkpoints.Row209
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row210 : List (List ℤ) := glz_next_row% 209 from row209

glz_check_next 209 from row209 as row210

theorem clipped210 : Rows.clipped 210 = row210 :=
  (congrArg (Rows.clippedNext 209) clipped209).trans nextRow210

end GLZ.CompactRows
