module

public import GLZ.Checkpoints.Row302
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 302 from (include_str ".."/".."/"data"/"probes-289-304.txt") with CompactRows.row302 using CompactRows.clipped302

end GLZ.Batched
