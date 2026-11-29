module

public import GLZ.Checked.Order108
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row109 : List (List ℤ) := glz_next_row% 108 from row108

theorem clipped109 : Rows.clipped 109 = row109 :=
  (congrArg (Rows.clippedNext 108) clipped108).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 109 from (include_str ".."/".."/"data"/"probes-097-112.txt") with Checkpoints.row109 using Checkpoints.clipped109

end GLZ.Checked
