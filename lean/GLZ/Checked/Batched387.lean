module

public import GLZ.Checkpoints.Row387
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 387 from (include_str ".."/".."/"data"/"probes-385-398.txt") with CompactRows.row387 using CompactRows.clipped387

end GLZ.Batched
