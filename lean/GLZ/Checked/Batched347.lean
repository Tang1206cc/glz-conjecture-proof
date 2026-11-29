module

public import GLZ.Checkpoints.Row347
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 347 from (include_str ".."/".."/"data"/"probes-337-352.txt") with CompactRows.row347 using CompactRows.clipped347

end GLZ.Batched
