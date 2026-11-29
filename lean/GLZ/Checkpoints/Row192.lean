module

public import GLZ.Checkpoints.Row191
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row192 : List (List ℤ) := glz_next_row% 191 from row191

glz_check_next 191 from row191 as row192

theorem clipped192 : Rows.clipped 192 = row192 :=
  (congrArg (Rows.clippedNext 191) clipped191).trans nextRow192

end GLZ.CompactRows
