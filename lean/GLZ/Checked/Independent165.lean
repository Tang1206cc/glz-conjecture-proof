module

public import GLZ.Checkpoints.Row165
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 165 from (include_str ".."/".."/"data"/"probes-161-176.txt") with CompactRows.row165 using CompactRows.clipped165

end GLZ.Independent
