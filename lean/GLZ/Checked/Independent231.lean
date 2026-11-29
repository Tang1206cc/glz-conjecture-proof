module

public import GLZ.Checkpoints.Row231
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 231 from (include_str ".."/".."/"data"/"probes-225-240.txt") with CompactRows.row231 using CompactRows.clipped231

end GLZ.Independent
