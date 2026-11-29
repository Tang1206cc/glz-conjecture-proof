module

public import GLZ.Checkpoints.Row349
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 349 from (include_str ".."/".."/"data"/"probes-337-352.txt") with CompactRows.row349 using CompactRows.clipped349

end GLZ.Batched
