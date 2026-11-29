module

public import GLZ.Checkpoints.Row221
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 221 from (include_str ".."/".."/"data"/"probes-209-224.txt") with CompactRows.row221 using CompactRows.clipped221

end GLZ.Batched
