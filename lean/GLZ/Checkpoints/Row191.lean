module

public import GLZ.Checkpoints.Row190
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row191 : List (List ℤ) := glz_next_row% 190 from row190

glz_check_next 190 from row190 as row191

theorem clipped191 : Rows.clipped 191 = row191 :=
  (congrArg (Rows.clippedNext 190) clipped190).trans nextRow191

end GLZ.CompactRows
