module

public import GLZ.Checkpoints.Row117
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 117 from (include_str ".."/".."/"data"/"probes-113-128.txt") with CompactRows.row117 using CompactRows.clipped117

end GLZ.Independent
