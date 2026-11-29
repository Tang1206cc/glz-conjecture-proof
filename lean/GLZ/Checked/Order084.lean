module

public import GLZ.Checked.Order083
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row84 : List (List ℤ) := glz_next_row% 83 from row83

theorem clipped84 : Rows.clipped 84 = row84 :=
  (congrArg (Rows.clippedNext 83) clipped83).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 84 from (include_str ".."/".."/"data"/"probes-081-096.txt") with Checkpoints.row84 using Checkpoints.clipped84

end GLZ.Checked
