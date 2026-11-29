module

public import GLZ.Checked.Order107
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row108 : List (List ℤ) := glz_next_row% 107 from row107

theorem clipped108 : Rows.clipped 108 = row108 :=
  (congrArg (Rows.clippedNext 107) clipped107).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 108 from (include_str ".."/".."/"data"/"probes-097-112.txt") with Checkpoints.row108 using Checkpoints.clipped108

end GLZ.Checked
