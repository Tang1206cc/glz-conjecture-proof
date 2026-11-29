module

public import GLZ.Checkpoints.Row149
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row150 : List (List ℤ) := glz_next_row% 149 from row149

glz_check_next 149 from row149 as row150

theorem clipped150 : Rows.clipped 150 = row150 :=
  (congrArg (Rows.clippedNext 149) clipped149).trans nextRow150

end GLZ.CompactRows
