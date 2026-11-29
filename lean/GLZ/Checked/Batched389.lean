module

public import GLZ.Checkpoints.Row389
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 389 from (include_str ".."/".."/"data"/"probes-385-398.txt") with CompactRows.row389 using CompactRows.clipped389

end GLZ.Batched
