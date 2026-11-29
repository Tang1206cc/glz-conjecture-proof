module

public import GLZ.Checkpoints.Row371
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 371 from (include_str ".."/".."/"data"/"probes-369-384.txt") with CompactRows.row371 using CompactRows.clipped371

end GLZ.Batched
