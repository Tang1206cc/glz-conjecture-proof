module

public import GLZ.Checkpoints.Row154
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row155 : List (List ℤ) := glz_next_row% 154 from row154

glz_check_next 154 from row154 as row155

theorem clipped155 : Rows.clipped 155 = row155 :=
  (congrArg (Rows.clippedNext 154) clipped154).trans nextRow155

end GLZ.CompactRows
