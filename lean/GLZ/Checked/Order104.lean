module

public import GLZ.Checked.Order103
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row104 : List (List ℤ) := glz_next_row% 103 from row103

theorem clipped104 : Rows.clipped 104 = row104 :=
  (congrArg (Rows.clippedNext 103) clipped103).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 104 from (include_str ".."/".."/"data"/"probes-097-112.txt") with Checkpoints.row104 using Checkpoints.clipped104

end GLZ.Checked
