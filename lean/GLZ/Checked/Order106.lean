module

public import GLZ.Checked.Order105
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row106 : List (List ℤ) := glz_next_row% 105 from row105

theorem clipped106 : Rows.clipped 106 = row106 :=
  (congrArg (Rows.clippedNext 105) clipped105).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 106 from (include_str ".."/".."/"data"/"probes-097-112.txt") with Checkpoints.row106 using Checkpoints.clipped106

end GLZ.Checked
