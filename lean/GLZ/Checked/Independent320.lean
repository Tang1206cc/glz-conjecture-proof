module

public import GLZ.Checkpoints.Row320
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 320 from (include_str ".."/".."/"data"/"probes-305-320.txt") with CompactRows.row320 using CompactRows.clipped320

end GLZ.Independent
