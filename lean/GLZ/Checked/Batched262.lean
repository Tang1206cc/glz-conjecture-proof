module

public import GLZ.Checkpoints.Row262
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 262 from (include_str ".."/".."/"data"/"probes-257-272.txt") with CompactRows.row262 using CompactRows.clipped262

end GLZ.Batched
