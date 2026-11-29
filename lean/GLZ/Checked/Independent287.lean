module

public import GLZ.Checkpoints.Row287
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 287 from (include_str ".."/".."/"data"/"probes-273-288.txt") with CompactRows.row287 using CompactRows.clipped287

end GLZ.Independent
