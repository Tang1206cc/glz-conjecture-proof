module

public import GLZ.Checkpoints.C033040
public import GLZ.FiniteBand
meta import GLZ.GenerateColumns

@[expose] public section

namespace GLZ.Checked

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

glz_check_order 36 from (include_str ".."/".."/"data"/"probes-033-048.txt") using Checkpoints.valid36

end GLZ.Checked
