module

public import GLZ.Checkpoints.Row235
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 235 from (include_str ".."/".."/"data"/"probes-225-240.txt") with CompactRows.row235 using CompactRows.clipped235

end GLZ.Batched
