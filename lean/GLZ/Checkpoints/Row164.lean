module

public import GLZ.Checkpoints.Row163
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row164 : List (List ℤ) := glz_next_row% 163 from row163

glz_check_next 163 from row163 as row164

theorem clipped164 : Rows.clipped 164 = row164 :=
  (congrArg (Rows.clippedNext 163) clipped163).trans nextRow164

end GLZ.CompactRows
