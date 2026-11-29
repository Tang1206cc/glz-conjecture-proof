module

public import GLZ.Checkpoints.Row344
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row345 : List (List ℤ) := glz_next_row% 344 from row344

glz_check_next 344 from row344 as row345

theorem clipped345 : Rows.clipped 345 = row345 :=
  (congrArg (Rows.clippedNext 344) clipped344).trans nextRow345

end GLZ.CompactRows
