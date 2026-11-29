module

public import GLZ.Checked.Order109
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row110 : List (List ℤ) := glz_next_row% 109 from row109

theorem clipped110 : Rows.clipped 110 = row110 :=
  (congrArg (Rows.clippedNext 109) clipped109).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 110 from (include_str ".."/".."/"data"/"probes-097-112.txt") with Checkpoints.row110 using Checkpoints.clipped110

end GLZ.Checked
