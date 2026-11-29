module

public import GLZ.Checkpoints.Row260
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 260 from (include_str ".."/".."/"data"/"probes-257-272.txt") with CompactRows.row260 using CompactRows.clipped260

end GLZ.Independent
