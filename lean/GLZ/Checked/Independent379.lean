module

public import GLZ.Checkpoints.Row379
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 379 from (include_str ".."/".."/"data"/"probes-369-384.txt") with CompactRows.row379 using CompactRows.clipped379

end GLZ.Independent
