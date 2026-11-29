module

public import GLZ.Checkpoints.Row175
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 175 from (include_str ".."/".."/"data"/"probes-161-176.txt") with CompactRows.row175 using CompactRows.clipped175

end GLZ.Batched
