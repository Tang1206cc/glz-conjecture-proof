module

public import GLZ.Checkpoints.Row395
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 395 from (include_str ".."/".."/"data"/"probes-385-398.txt") with CompactRows.row395 using CompactRows.clipped395

end GLZ.Independent
