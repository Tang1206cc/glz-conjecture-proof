module

public import GLZ.Checkpoints.Row386
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row387 : List (List ℤ) := glz_next_row% 386 from row386

glz_check_next 386 from row386 as row387

theorem clipped387 : Rows.clipped 387 = row387 :=
  (congrArg (Rows.clippedNext 386) clipped386).trans nextRow387

end GLZ.CompactRows
