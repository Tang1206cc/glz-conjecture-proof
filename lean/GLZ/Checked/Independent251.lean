module

public import GLZ.Checkpoints.Row251
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 251 from (include_str ".."/".."/"data"/"probes-241-256.txt") with CompactRows.row251 using CompactRows.clipped251

end GLZ.Independent
