module

public import GLZ.Checkpoints.Row273
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 273 from (include_str ".."/".."/"data"/"probes-273-288.txt") with CompactRows.row273 using CompactRows.clipped273

end GLZ.Batched
