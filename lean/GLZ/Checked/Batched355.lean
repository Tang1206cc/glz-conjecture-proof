module

public import GLZ.Checkpoints.Row355
meta import GLZ.ReadBatchColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Batched

glz_read_order_batched 355 from (include_str ".."/".."/"data"/"probes-353-368.txt") with CompactRows.row355 using CompactRows.clipped355

end GLZ.Batched
