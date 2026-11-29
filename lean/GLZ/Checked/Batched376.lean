module

public import GLZ.Checkpoints.Row376
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 376 from (include_str ".."/".."/"data"/"probes-369-384.txt") with CompactRows.row376 using CompactRows.clipped376

end GLZ.Batched
