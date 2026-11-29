module

public import GLZ.Checkpoints.Row304
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 304 from (include_str ".."/".."/"data"/"probes-289-304.txt") with CompactRows.row304 using CompactRows.clipped304

end GLZ.Independent
