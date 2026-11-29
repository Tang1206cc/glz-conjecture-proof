module

public import GLZ.Checked.Order101
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row102 : List (List ℤ) := glz_next_row% 101 from row101

theorem clipped102 : Rows.clipped 102 = row102 :=
  (congrArg (Rows.clippedNext 101) clipped101).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 102 from (include_str ".."/".."/"data"/"probes-097-112.txt") with Checkpoints.row102 using Checkpoints.clipped102

end GLZ.Checked
