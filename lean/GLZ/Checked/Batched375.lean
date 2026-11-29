module

public import GLZ.Checkpoints.Row375
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 375 from (include_str ".."/".."/"data"/"probes-369-384.txt") with CompactRows.row375 using CompactRows.clipped375

end GLZ.Batched
