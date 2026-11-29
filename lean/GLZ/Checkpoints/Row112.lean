module

public import GLZ.Checkpoints.Row111
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row112 : List (List ℤ) := glz_next_row% 111 from row111

glz_check_next 111 from row111 as row112

theorem clipped112 : Rows.clipped 112 = row112 :=
  (congrArg (Rows.clippedNext 111) clipped111).trans nextRow112

end GLZ.CompactRows
