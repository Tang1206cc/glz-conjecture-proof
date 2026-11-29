module

public import GLZ.Checked.Order084
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row85 : List (List ℤ) := glz_next_row% 84 from row84

theorem clipped85 : Rows.clipped 85 = row85 :=
  (congrArg (Rows.clippedNext 84) clipped84).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 85 from (include_str ".."/".."/"data"/"probes-081-096.txt") with Checkpoints.row85 using Checkpoints.clipped85

end GLZ.Checked
