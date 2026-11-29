module

public import GLZ.Checkpoints.Row219
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 219 from (include_str ".."/".."/"data"/"probes-209-224.txt") with CompactRows.row219 using CompactRows.clipped219

end GLZ.Batched
