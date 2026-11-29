module

public import GLZ.Checkpoints.Row307
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 307 from (include_str ".."/".."/"data"/"probes-305-320.txt") with CompactRows.row307 using CompactRows.clipped307

end GLZ.Batched
