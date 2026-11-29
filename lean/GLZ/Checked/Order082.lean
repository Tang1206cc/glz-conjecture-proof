module

public import GLZ.Checked.Order081
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row82 : List (List ℤ) := glz_next_row% 81 from row81

theorem clipped82 : Rows.clipped 82 = row82 :=
  (congrArg (Rows.clippedNext 81) clipped81).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 82 from (include_str ".."/".."/"data"/"probes-081-096.txt") with Checkpoints.row82 using Checkpoints.clipped82

end GLZ.Checked
