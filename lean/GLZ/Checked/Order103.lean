module

public import GLZ.Checked.Order102
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row103 : List (List ℤ) := glz_next_row% 102 from row102

theorem clipped103 : Rows.clipped 103 = row103 :=
  (congrArg (Rows.clippedNext 102) clipped102).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 103 from (include_str ".."/".."/"data"/"probes-097-112.txt") with Checkpoints.row103 using Checkpoints.clipped103

end GLZ.Checked
