module

public import GLZ.Checkpoints.Row263
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 263 from (include_str ".."/".."/"data"/"probes-257-272.txt") with CompactRows.row263 using CompactRows.clipped263

end GLZ.Batched
