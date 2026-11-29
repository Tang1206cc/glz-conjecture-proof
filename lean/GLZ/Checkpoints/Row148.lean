module

public import GLZ.Checkpoints.Row147
public import GLZ.RowEntries
meta import GLZ.CheckpointAccess
meta import GLZ.ReadRowEntries

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.CompactRows

-- The kernel reduces this data and the elaborator reads its syntax.
noncomputable def row148 : List (List ℤ) := glz_next_row% 147 from row147

glz_check_next 147 from row147 as row148

theorem clipped148 : Rows.clipped 148 = row148 :=
  (congrArg (Rows.clippedNext 147) clipped147).trans nextRow148

end GLZ.CompactRows
