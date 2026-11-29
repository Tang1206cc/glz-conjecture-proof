module

public import GLZ.Checkpoints.Row174
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row175 : List (List ℤ) := glz_next_row% 174 from row174

glz_check_next 174 from row174 as row175

theorem clipped175 : Rows.clipped 175 = row175 :=
  (congrArg (Rows.clippedNext 174) clipped174).trans nextRow175

end GLZ.CompactRows
