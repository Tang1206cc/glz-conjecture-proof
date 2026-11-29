module

public import GLZ.Checkpoints.Row346
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row347 : List (List ℤ) := glz_next_row% 346 from row346

glz_check_next 346 from row346 as row347

theorem clipped347 : Rows.clipped 347 = row347 :=
  (congrArg (Rows.clippedNext 346) clipped346).trans nextRow347

end GLZ.CompactRows
