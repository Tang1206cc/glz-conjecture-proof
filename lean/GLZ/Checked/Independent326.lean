module

public import GLZ.Checkpoints.Row326
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 326 from (include_str ".."/".."/"data"/"probes-321-336.txt") with CompactRows.row326 using CompactRows.clipped326

end GLZ.Independent
