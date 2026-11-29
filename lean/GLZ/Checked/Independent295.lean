module

public import GLZ.Checkpoints.Row295
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 295 from (include_str ".."/".."/"data"/"probes-289-304.txt") with CompactRows.row295 using CompactRows.clipped295

end GLZ.Independent
