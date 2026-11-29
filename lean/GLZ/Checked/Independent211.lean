module

public import GLZ.Checkpoints.Row211
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 211 from (include_str ".."/".."/"data"/"probes-209-224.txt") with CompactRows.row211 using CompactRows.clipped211

end GLZ.Independent
