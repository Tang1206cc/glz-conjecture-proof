module

public import GLZ.Checkpoints.Row110
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row111 : List (List ℤ) := glz_next_row% 110 from row110

glz_check_next 110 from row110 as row111

theorem clipped111 : Rows.clipped 111 = row111 :=
  (congrArg (Rows.clippedNext 110) clipped110).trans nextRow111

end GLZ.CompactRows
