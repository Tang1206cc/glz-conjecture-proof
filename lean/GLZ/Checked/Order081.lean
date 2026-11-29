module

public import GLZ.Checked.Order080
public import GLZ.ClippedRows
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Checkpoints

def row81 : List (List ℤ) := glz_next_row% 80 from row80

theorem clipped81 : Rows.clipped 81 = row81 :=
  (congrArg (Rows.clippedNext 80) ((Rows.clipped_eq_small (by decide : 2*80 < 400)).trans valid80)).trans (by decide +kernel)

end GLZ.Checkpoints

namespace GLZ.Checked

glz_read_order 81 from (include_str ".."/".."/"data"/"probes-081-096.txt") with Checkpoints.row81 using Checkpoints.clipped81

end GLZ.Checked
