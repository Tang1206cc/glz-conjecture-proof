module

public import GLZ.Checkpoints.Row172
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 172 from (include_str ".."/".."/"data"/"probes-161-176.txt") with CompactRows.row172 using CompactRows.clipped172

end GLZ.Independent
