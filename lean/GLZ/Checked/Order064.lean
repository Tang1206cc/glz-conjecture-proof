module

public import GLZ.Checkpoints.C057064
public import GLZ.Checked.Order063
meta import GLZ.GenerateColumns

@[expose] public section

namespace GLZ.Checked

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

glz_check_order 64 from (include_str ".."/".."/"data"/"probes-049-064.txt") using Checkpoints.valid64

end GLZ.Checked
