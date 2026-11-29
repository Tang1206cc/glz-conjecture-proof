module

public import GLZ.Checkpoints.C041048
public import GLZ.Checked.Order045
meta import GLZ.GenerateColumns

@[expose] public section

namespace GLZ.Checked

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

glz_check_order 46 from (include_str ".."/".."/"data"/"probes-033-048.txt") using Checkpoints.valid46

end GLZ.Checked
