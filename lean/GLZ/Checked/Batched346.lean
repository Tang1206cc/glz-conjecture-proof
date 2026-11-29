module

public import GLZ.Checkpoints.Row346
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 346 from (include_str ".."/".."/"data"/"probes-337-352.txt") with CompactRows.row346 using CompactRows.clipped346

end GLZ.Batched
