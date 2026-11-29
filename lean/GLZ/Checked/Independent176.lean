module

public import GLZ.Checkpoints.Row176
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 176 from (include_str ".."/".."/"data"/"probes-161-176.txt") with CompactRows.row176 using CompactRows.clipped176

end GLZ.Independent
