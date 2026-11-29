module

public import GLZ.Checkpoints.Row370
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 370 from (include_str ".."/".."/"data"/"probes-369-384.txt") with CompactRows.row370 using CompactRows.clipped370

end GLZ.Independent
