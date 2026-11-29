module

public import GLZ.Checkpoints.Row175
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 175 from (include_str ".."/".."/"data"/"probes-161-176.txt") with CompactRows.row175 using CompactRows.clipped175

end GLZ.Independent
