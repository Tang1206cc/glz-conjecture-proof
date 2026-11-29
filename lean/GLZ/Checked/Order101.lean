module

public import GLZ.Checked.Order100
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row101 : List (List ℤ) := glz_next_row% 100 from row100

theorem clipped101 : Rows.clipped 101 = row101 :=
  (congrArg (Rows.clippedNext 100) clipped100).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 101 from (include_str ".."/".."/"data"/"probes-097-112.txt") with Checkpoints.row101 using Checkpoints.clipped101

end GLZ.Checked
