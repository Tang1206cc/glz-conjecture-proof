module

public import GLZ.Checkpoints.Row266
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 266 from (include_str ".."/".."/"data"/"probes-257-272.txt") with CompactRows.row266 using CompactRows.clipped266

end GLZ.Batched
