module

public import GLZ.Checked.Order093
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row94 : List (List ℤ) := glz_next_row% 93 from row93

theorem clipped94 : Rows.clipped 94 = row94 :=
  (congrArg (Rows.clippedNext 93) clipped93).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 94 from (include_str ".."/".."/"data"/"probes-081-096.txt") with Checkpoints.row94 using Checkpoints.clipped94

end GLZ.Checked
