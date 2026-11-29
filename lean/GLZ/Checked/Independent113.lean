module

public import GLZ.Checkpoints.Row113
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 113 from (include_str ".."/".."/"data"/"probes-113-128.txt") with CompactRows.row113 using CompactRows.clipped113

end GLZ.Independent
