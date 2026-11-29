module

public import GLZ.Checked.Order092
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row93 : List (List ℤ) := glz_next_row% 92 from row92

theorem clipped93 : Rows.clipped 93 = row93 :=
  (congrArg (Rows.clippedNext 92) clipped92).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 93 from (include_str ".."/".."/"data"/"probes-081-096.txt") with Checkpoints.row93 using Checkpoints.clipped93

end GLZ.Checked
