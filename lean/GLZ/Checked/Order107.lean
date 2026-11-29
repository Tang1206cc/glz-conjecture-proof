module

public import GLZ.Checked.Order106
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row107 : List (List ℤ) := glz_next_row% 106 from row106

theorem clipped107 : Rows.clipped 107 = row107 :=
  (congrArg (Rows.clippedNext 106) clipped106).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 107 from (include_str ".."/".."/"data"/"probes-097-112.txt") with Checkpoints.row107 using Checkpoints.clipped107

end GLZ.Checked
