module

public import GLZ.Checkpoints.Row271
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 271 from (include_str ".."/".."/"data"/"probes-257-272.txt") with CompactRows.row271 using CompactRows.clipped271

end GLZ.Batched
