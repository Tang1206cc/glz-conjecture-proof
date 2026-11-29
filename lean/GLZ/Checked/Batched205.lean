module

public import GLZ.Checkpoints.Row205
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 205 from (include_str ".."/".."/"data"/"probes-193-208.txt") with CompactRows.row205 using CompactRows.clipped205

end GLZ.Batched
