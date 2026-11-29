module

public import GLZ.Checked.Order096
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row97 : List (List ℤ) := glz_next_row% 96 from row96

theorem clipped97 : Rows.clipped 97 = row97 :=
  (congrArg (Rows.clippedNext 96) clipped96).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 97 from (include_str ".."/".."/"data"/"probes-097-112.txt") with Checkpoints.row97 using Checkpoints.clipped97

end GLZ.Checked
