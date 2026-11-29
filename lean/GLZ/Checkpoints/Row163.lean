module

public import GLZ.Checkpoints.Row162
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row163 : List (List ℤ) := glz_next_row% 162 from row162

glz_check_next 162 from row162 as row163

theorem clipped163 : Rows.clipped 163 = row163 :=
  (congrArg (Rows.clippedNext 162) clipped162).trans nextRow163

end GLZ.CompactRows
