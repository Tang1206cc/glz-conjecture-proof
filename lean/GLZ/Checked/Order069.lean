module

public import GLZ.Checkpoints.C065072
public import GLZ.Checked.Order068
meta import GLZ.GenerateColumns

@[expose] public section

namespace GLZ.Checked

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

glz_check_order 69 from (include_str ".."/".."/"data"/"probes-065-080.txt") using Checkpoints.valid69

end GLZ.Checked
