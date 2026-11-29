module

public import GLZ.Checkpoints.Row154
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 154 from (include_str ".."/".."/"data"/"probes-145-160.txt") with CompactRows.row154 using CompactRows.clipped154

end GLZ.Independent
