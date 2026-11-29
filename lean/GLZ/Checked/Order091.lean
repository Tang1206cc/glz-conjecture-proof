module

public import GLZ.Checked.Order090
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row91 : List (List ℤ) := glz_next_row% 90 from row90

theorem clipped91 : Rows.clipped 91 = row91 :=
  (congrArg (Rows.clippedNext 90) clipped90).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 91 from (include_str ".."/".."/"data"/"probes-081-096.txt") with Checkpoints.row91 using Checkpoints.clipped91

end GLZ.Checked
