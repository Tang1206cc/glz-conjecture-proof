module

public import GLZ.Checkpoints.Row207
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 207 from (include_str ".."/".."/"data"/"probes-193-208.txt") with CompactRows.row207 using CompactRows.clipped207

end GLZ.Independent
