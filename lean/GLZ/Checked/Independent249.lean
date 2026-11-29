module

public import GLZ.Checkpoints.Row249
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 249 from (include_str ".."/".."/"data"/"probes-241-256.txt") with CompactRows.row249 using CompactRows.clipped249

end GLZ.Independent
