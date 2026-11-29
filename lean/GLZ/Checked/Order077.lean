module

public import GLZ.Checkpoints.C073080
public import GLZ.Checked.Order076
meta import GLZ.GenerateColumns

@[expose] public section

namespace GLZ.Checked

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

glz_check_order 77 from (include_str ".."/".."/"data"/"probes-065-080.txt") using Checkpoints.valid77

end GLZ.Checked
