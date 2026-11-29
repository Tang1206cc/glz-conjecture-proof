module

public import GLZ.Checkpoints.Row294
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 294 from (include_str ".."/".."/"data"/"probes-289-304.txt") with CompactRows.row294 using CompactRows.clipped294

end GLZ.Batched
