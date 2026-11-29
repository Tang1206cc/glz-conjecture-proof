module

public import GLZ.Checkpoints.Row169
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row170 : List (List ℤ) := glz_next_row% 169 from row169

glz_check_next 169 from row169 as row170

theorem clipped170 : Rows.clipped 170 = row170 :=
  (congrArg (Rows.clippedNext 169) clipped169).trans nextRow170

end GLZ.CompactRows
