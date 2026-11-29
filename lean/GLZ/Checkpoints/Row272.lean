module

public import GLZ.Checkpoints.Row271
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row272 : List (List ℤ) := glz_next_row% 271 from row271

glz_check_next 271 from row271 as row272

theorem clipped272 : Rows.clipped 272 = row272 :=
  (congrArg (Rows.clippedNext 271) clipped271).trans nextRow272

end GLZ.CompactRows
