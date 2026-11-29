module

public import GLZ.Checkpoints.Row194
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 194 from (include_str ".."/".."/"data"/"probes-193-208.txt") with CompactRows.row194 using CompactRows.clipped194

end GLZ.Independent
