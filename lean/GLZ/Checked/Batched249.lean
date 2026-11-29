module

public import GLZ.Checkpoints.Row249
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 249 from (include_str ".."/".."/"data"/"probes-241-256.txt") with CompactRows.row249 using CompactRows.clipped249

end GLZ.Batched
