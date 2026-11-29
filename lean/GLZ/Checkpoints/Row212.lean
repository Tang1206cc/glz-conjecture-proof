module

public import GLZ.Checkpoints.Row211
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row212 : List (List ℤ) := glz_next_row% 211 from row211

glz_check_next 211 from row211 as row212

theorem clipped212 : Rows.clipped 212 = row212 :=
  (congrArg (Rows.clippedNext 211) clipped211).trans nextRow212

end GLZ.CompactRows
