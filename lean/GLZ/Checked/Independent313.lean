module

public import GLZ.Checkpoints.Row313
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 313 from (include_str ".."/".."/"data"/"probes-305-320.txt") with CompactRows.row313 using CompactRows.clipped313

end GLZ.Independent
