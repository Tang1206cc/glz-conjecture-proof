module

public import GLZ.Checkpoints.Row183
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 183 from (include_str ".."/".."/"data"/"probes-177-192.txt") with CompactRows.row183 using CompactRows.clipped183

end GLZ.Independent
