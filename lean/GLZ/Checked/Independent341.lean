module

public import GLZ.Checkpoints.Row341
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 341 from (include_str ".."/".."/"data"/"probes-337-352.txt") with CompactRows.row341 using CompactRows.clipped341

end GLZ.Independent
