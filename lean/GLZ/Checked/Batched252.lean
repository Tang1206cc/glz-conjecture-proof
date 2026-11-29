module

public import GLZ.Checkpoints.Row252
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 252 from (include_str ".."/".."/"data"/"probes-241-256.txt") with CompactRows.row252 using CompactRows.clipped252

end GLZ.Batched
