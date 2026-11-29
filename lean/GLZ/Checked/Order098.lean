module

public import GLZ.Checked.Order097
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row98 : List (List ℤ) := glz_next_row% 97 from row97

theorem clipped98 : Rows.clipped 98 = row98 :=
  (congrArg (Rows.clippedNext 97) clipped97).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 98 from (include_str ".."/".."/"data"/"probes-097-112.txt") with Checkpoints.row98 using Checkpoints.clipped98

end GLZ.Checked
