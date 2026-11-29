module

public import GLZ.Checkpoints.Row143
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 143 from (include_str ".."/".."/"data"/"probes-129-144.txt") with CompactRows.row143 using CompactRows.clipped143

end GLZ.Independent
