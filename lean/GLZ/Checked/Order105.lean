module

public import GLZ.Checked.Order104
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row105 : List (List ℤ) := glz_next_row% 104 from row104

theorem clipped105 : Rows.clipped 105 = row105 :=
  (congrArg (Rows.clippedNext 104) clipped104).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 105 from (include_str ".."/".."/"data"/"probes-097-112.txt") with Checkpoints.row105 using Checkpoints.clipped105

end GLZ.Checked
