module

public import GLZ.Checked.Order082
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row83 : List (List ℤ) := glz_next_row% 82 from row82

theorem clipped83 : Rows.clipped 83 = row83 :=
  (congrArg (Rows.clippedNext 82) clipped82).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 83 from (include_str ".."/".."/"data"/"probes-081-096.txt") with Checkpoints.row83 using Checkpoints.clipped83

end GLZ.Checked
