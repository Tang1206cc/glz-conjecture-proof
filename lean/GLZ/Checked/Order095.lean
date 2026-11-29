module

public import GLZ.Checked.Order094
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row95 : List (List ℤ) := glz_next_row% 94 from row94

theorem clipped95 : Rows.clipped 95 = row95 :=
  (congrArg (Rows.clippedNext 94) clipped94).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 95 from (include_str ".."/".."/"data"/"probes-081-096.txt") with Checkpoints.row95 using Checkpoints.clipped95

end GLZ.Checked
