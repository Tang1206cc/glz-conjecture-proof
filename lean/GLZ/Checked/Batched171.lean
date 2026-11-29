module

public import GLZ.Checkpoints.Row171
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 171 from (include_str ".."/".."/"data"/"probes-161-176.txt") with CompactRows.row171 using CompactRows.clipped171

end GLZ.Batched
