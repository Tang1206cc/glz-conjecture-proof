module

public import GLZ.Checkpoints.Row321
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 321 from (include_str ".."/".."/"data"/"probes-321-336.txt") with CompactRows.row321 using CompactRows.clipped321

end GLZ.Batched
