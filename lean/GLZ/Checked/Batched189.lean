module

public import GLZ.Checkpoints.Row189
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 189 from (include_str ".."/".."/"data"/"probes-177-192.txt") with CompactRows.row189 using CompactRows.clipped189

end GLZ.Batched
