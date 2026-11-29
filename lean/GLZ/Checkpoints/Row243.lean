module

public import GLZ.Checkpoints.Row242
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row243 : List (List ℤ) := glz_next_row% 242 from row242

glz_check_next 242 from row242 as row243

theorem clipped243 : Rows.clipped 243 = row243 :=
  (congrArg (Rows.clippedNext 242) clipped242).trans nextRow243

end GLZ.CompactRows
