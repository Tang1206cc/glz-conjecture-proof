module

public import GLZ.Checkpoints.Row322
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 322 from (include_str ".."/".."/"data"/"probes-321-336.txt") with CompactRows.row322 using CompactRows.clipped322

end GLZ.Batched
