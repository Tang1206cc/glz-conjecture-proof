module

public import GLZ.Checked.Order095
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row96 : List (List ℤ) := glz_next_row% 95 from row95

theorem clipped96 : Rows.clipped 96 = row96 :=
  (congrArg (Rows.clippedNext 95) clipped95).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 96 from (include_str ".."/".."/"data"/"probes-081-096.txt") with Checkpoints.row96 using Checkpoints.clipped96

end GLZ.Checked
