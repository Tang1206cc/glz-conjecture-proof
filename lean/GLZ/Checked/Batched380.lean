module

public import GLZ.Checkpoints.Row380
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 380 from (include_str ".."/".."/"data"/"probes-369-384.txt") with CompactRows.row380 using CompactRows.clipped380

end GLZ.Batched
