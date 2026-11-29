module

public import GLZ.Checked.Order086
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row87 : List (List ℤ) := glz_next_row% 86 from row86

theorem clipped87 : Rows.clipped 87 = row87 :=
  (congrArg (Rows.clippedNext 86) clipped86).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 87 from (include_str ".."/".."/"data"/"probes-081-096.txt") with Checkpoints.row87 using Checkpoints.clipped87

end GLZ.Checked
