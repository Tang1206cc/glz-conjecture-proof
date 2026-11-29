module

public import GLZ.Checkpoints.Row204
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 204 from (include_str ".."/".."/"data"/"probes-193-208.txt") with CompactRows.row204 using CompactRows.clipped204

end GLZ.Independent
