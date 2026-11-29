module

public import GLZ.Checkpoints.Row199
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 199 from (include_str ".."/".."/"data"/"probes-193-208.txt") with CompactRows.row199 using CompactRows.clipped199

end GLZ.Batched
