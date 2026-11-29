module

public import GLZ.Checkpoints.Row223
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 223 from (include_str ".."/".."/"data"/"probes-209-224.txt") with CompactRows.row223 using CompactRows.clipped223

end GLZ.Independent
