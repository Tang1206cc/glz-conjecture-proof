module

public import GLZ.Checked.Order085
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row86 : List (List ℤ) := glz_next_row% 85 from row85

theorem clipped86 : Rows.clipped 86 = row86 :=
  (congrArg (Rows.clippedNext 85) clipped85).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 86 from (include_str ".."/".."/"data"/"probes-081-096.txt") with Checkpoints.row86 using Checkpoints.clipped86

end GLZ.Checked
