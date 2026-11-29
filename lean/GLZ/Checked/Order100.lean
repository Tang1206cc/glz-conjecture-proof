module

public import GLZ.Checked.Order099
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row100 : List (List ℤ) := glz_next_row% 99 from row99

theorem clipped100 : Rows.clipped 100 = row100 :=
  (congrArg (Rows.clippedNext 99) clipped99).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 100 from (include_str ".."/".."/"data"/"probes-097-112.txt") with Checkpoints.row100 using Checkpoints.clipped100

end GLZ.Checked
