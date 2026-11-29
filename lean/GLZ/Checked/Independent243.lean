module

public import GLZ.Checkpoints.Row243
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 243 from (include_str ".."/".."/"data"/"probes-241-256.txt") with CompactRows.row243 using CompactRows.clipped243

end GLZ.Independent
