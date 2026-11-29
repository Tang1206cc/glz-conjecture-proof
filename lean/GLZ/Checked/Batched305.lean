module

public import GLZ.Checkpoints.Row305
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 305 from (include_str ".."/".."/"data"/"probes-305-320.txt") with CompactRows.row305 using CompactRows.clipped305

end GLZ.Batched
