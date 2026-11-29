module

public import GLZ.Checked.Order098
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row99 : List (List ℤ) := glz_next_row% 98 from row98

theorem clipped99 : Rows.clipped 99 = row99 :=
  (congrArg (Rows.clippedNext 98) clipped98).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 99 from (include_str ".."/".."/"data"/"probes-097-112.txt") with Checkpoints.row99 using Checkpoints.clipped99

end GLZ.Checked
