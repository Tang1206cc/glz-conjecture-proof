module

public import GLZ.Checkpoints.Row333
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 333 from (include_str ".."/".."/"data"/"probes-321-336.txt") with CompactRows.row333 using CompactRows.clipped333

end GLZ.Independent
