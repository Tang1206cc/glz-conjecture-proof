module

public import GLZ.Checkpoints.Row229
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 229 from (include_str ".."/".."/"data"/"probes-225-240.txt") with CompactRows.row229 using CompactRows.clipped229

end GLZ.Independent
