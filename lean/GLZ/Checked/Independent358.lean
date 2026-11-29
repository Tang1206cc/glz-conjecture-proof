module

public import GLZ.Checkpoints.Row358
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 358 from (include_str ".."/".."/"data"/"probes-353-368.txt") with CompactRows.row358 using CompactRows.clipped358

end GLZ.Independent
