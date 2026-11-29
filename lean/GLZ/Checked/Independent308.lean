module

public import GLZ.Checkpoints.Row308
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 308 from (include_str ".."/".."/"data"/"probes-305-320.txt") with CompactRows.row308 using CompactRows.clipped308

end GLZ.Independent
