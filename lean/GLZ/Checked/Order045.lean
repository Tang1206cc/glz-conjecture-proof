module

public import GLZ.Checkpoints.C041048
public import GLZ.Checked.Order044
meta import GLZ.GenerateColumns

@[expose] public section

namespace GLZ.Checked

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

glz_check_order 45 from (include_str ".."/".."/"data"/"probes-033-048.txt") using Checkpoints.valid45

end GLZ.Checked
