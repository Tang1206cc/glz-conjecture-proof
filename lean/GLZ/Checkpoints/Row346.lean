module

public import GLZ.Checkpoints.Row345
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row346 : List (List ℤ) := glz_next_row% 345 from row345

glz_check_next 345 from row345 as row346

theorem clipped346 : Rows.clipped 346 = row346 :=
  (congrArg (Rows.clippedNext 345) clipped345).trans nextRow346

end GLZ.CompactRows
