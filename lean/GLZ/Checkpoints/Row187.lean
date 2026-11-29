module

public import GLZ.Checkpoints.Row186
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row187 : List (List ℤ) := glz_next_row% 186 from row186

glz_check_next 186 from row186 as row187

theorem clipped187 : Rows.clipped 187 = row187 :=
  (congrArg (Rows.clippedNext 186) clipped186).trans nextRow187

end GLZ.CompactRows
