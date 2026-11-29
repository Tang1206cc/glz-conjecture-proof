module

public import GLZ.Checkpoints.C049056
public import GLZ.Checked.Order053
meta import GLZ.GenerateColumns

@[expose] public section

namespace GLZ.Checked

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

glz_check_order 54 from (include_str ".."/".."/"data"/"probes-049-064.txt") using Checkpoints.valid54

end GLZ.Checked
