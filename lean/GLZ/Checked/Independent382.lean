module

public import GLZ.Checkpoints.Row382
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 382 from (include_str ".."/".."/"data"/"probes-369-384.txt") with CompactRows.row382 using CompactRows.clipped382

end GLZ.Independent
