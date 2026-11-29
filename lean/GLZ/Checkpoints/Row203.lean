module

public import GLZ.Checkpoints.Row202
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row203 : List (List ℤ) := glz_next_row% 202 from row202

glz_check_next 202 from row202 as row203

theorem clipped203 : Rows.clipped 203 = row203 :=
  (congrArg (Rows.clippedNext 202) clipped202).trans nextRow203

end GLZ.CompactRows
