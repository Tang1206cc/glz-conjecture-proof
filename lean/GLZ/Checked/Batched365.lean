module

public import GLZ.Checkpoints.Row365
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 365 from (include_str ".."/".."/"data"/"probes-353-368.txt") with CompactRows.row365 using CompactRows.clipped365

end GLZ.Batched
