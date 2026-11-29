module

public import GLZ.Checkpoints.Row230
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 230 from (include_str ".."/".."/"data"/"probes-225-240.txt") with CompactRows.row230 using CompactRows.clipped230

end GLZ.Independent
