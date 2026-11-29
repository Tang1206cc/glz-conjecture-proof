module

public import GLZ.Checkpoints.Row192
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 192 from (include_str ".."/".."/"data"/"probes-177-192.txt") with CompactRows.row192 using CompactRows.clipped192

end GLZ.Batched
