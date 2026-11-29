module

public import GLZ.Checked.Order088
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row89 : List (List ℤ) := glz_next_row% 88 from row88

theorem clipped89 : Rows.clipped 89 = row89 :=
  (congrArg (Rows.clippedNext 88) clipped88).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 89 from (include_str ".."/".."/"data"/"probes-081-096.txt") with Checkpoints.row89 using Checkpoints.clipped89

end GLZ.Checked
