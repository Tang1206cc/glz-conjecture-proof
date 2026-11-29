module

public import GLZ.Checkpoints.Row273
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row274 : List (List ℤ) := glz_next_row% 273 from row273

glz_check_next 273 from row273 as row274

theorem clipped274 : Rows.clipped 274 = row274 :=
  (congrArg (Rows.clippedNext 273) clipped273).trans nextRow274

end GLZ.CompactRows
