module

public import GLZ.Checkpoints.Row126
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 126 from (include_str ".."/".."/"data"/"probes-113-128.txt") with CompactRows.row126 using CompactRows.clipped126

end GLZ.Independent
