module

public import GLZ.Checked.Order087
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row88 : List (List ℤ) := glz_next_row% 87 from row87

theorem clipped88 : Rows.clipped 88 = row88 :=
  (congrArg (Rows.clippedNext 87) clipped87).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 88 from (include_str ".."/".."/"data"/"probes-081-096.txt") with Checkpoints.row88 using Checkpoints.clipped88

end GLZ.Checked
