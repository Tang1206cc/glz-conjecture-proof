module

public import GLZ.Checkpoints.Row201
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row202 : List (List ℤ) := glz_next_row% 201 from row201

glz_check_next 201 from row201 as row202

theorem clipped202 : Rows.clipped 202 = row202 :=
  (congrArg (Rows.clippedNext 201) clipped201).trans nextRow202

end GLZ.CompactRows
