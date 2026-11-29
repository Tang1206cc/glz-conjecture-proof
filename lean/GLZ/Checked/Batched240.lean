module

public import GLZ.Checkpoints.Row240
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 240 from (include_str ".."/".."/"data"/"probes-225-240.txt") with CompactRows.row240 using CompactRows.clipped240

end GLZ.Batched
