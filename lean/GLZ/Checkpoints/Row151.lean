module

public import GLZ.Checkpoints.Row150
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row151 : List (List ℤ) := glz_next_row% 150 from row150

glz_check_next 150 from row150 as row151

theorem clipped151 : Rows.clipped 151 = row151 :=
  (congrArg (Rows.clippedNext 150) clipped150).trans nextRow151

end GLZ.CompactRows
