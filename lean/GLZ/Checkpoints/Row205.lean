module

public import GLZ.Checkpoints.Row204
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row205 : List (List ℤ) := glz_next_row% 204 from row204

glz_check_next 204 from row204 as row205

theorem clipped205 : Rows.clipped 205 = row205 :=
  (congrArg (Rows.clippedNext 204) clipped204).trans nextRow205

end GLZ.CompactRows
