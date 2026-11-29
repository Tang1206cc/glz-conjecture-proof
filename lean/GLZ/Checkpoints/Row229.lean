module

public import GLZ.Checkpoints.Row228
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row229 : List (List ℤ) := glz_next_row% 228 from row228

glz_check_next 228 from row228 as row229

theorem clipped229 : Rows.clipped 229 = row229 :=
  (congrArg (Rows.clippedNext 228) clipped228).trans nextRow229

end GLZ.CompactRows
