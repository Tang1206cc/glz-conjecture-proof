module

public import GLZ.Checkpoints.Row151
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row152 : List (List ℤ) := glz_next_row% 151 from row151

glz_check_next 151 from row151 as row152

theorem clipped152 : Rows.clipped 152 = row152 :=
  (congrArg (Rows.clippedNext 151) clipped151).trans nextRow152

end GLZ.CompactRows
