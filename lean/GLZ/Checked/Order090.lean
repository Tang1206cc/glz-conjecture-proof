module

public import GLZ.Checked.Order089
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row90 : List (List ℤ) := glz_next_row% 89 from row89

theorem clipped90 : Rows.clipped 90 = row90 :=
  (congrArg (Rows.clippedNext 89) clipped89).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 90 from (include_str ".."/".."/"data"/"probes-081-096.txt") with Checkpoints.row90 using Checkpoints.clipped90

end GLZ.Checked
