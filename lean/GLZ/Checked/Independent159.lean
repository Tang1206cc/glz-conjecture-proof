module

public import GLZ.Checkpoints.Row159
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 159 from (include_str ".."/".."/"data"/"probes-145-160.txt") with CompactRows.row159 using CompactRows.clipped159

end GLZ.Independent
