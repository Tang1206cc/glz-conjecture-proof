module

public import GLZ.Checkpoints.Row171
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 171 from (include_str ".."/".."/"data"/"probes-161-176.txt") with CompactRows.row171 using CompactRows.clipped171

end GLZ.Independent
