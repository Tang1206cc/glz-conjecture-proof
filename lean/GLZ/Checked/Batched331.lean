module

public import GLZ.Checkpoints.Row331
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 331 from (include_str ".."/".."/"data"/"probes-321-336.txt") with CompactRows.row331 using CompactRows.clipped331

end GLZ.Batched
