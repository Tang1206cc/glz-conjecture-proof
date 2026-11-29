module

public import GLZ.Checkpoints.Row208
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row209 : List (List ℤ) := glz_next_row% 208 from row208

glz_check_next 208 from row208 as row209

theorem clipped209 : Rows.clipped 209 = row209 :=
  (congrArg (Rows.clippedNext 208) clipped208).trans nextRow209

end GLZ.CompactRows
