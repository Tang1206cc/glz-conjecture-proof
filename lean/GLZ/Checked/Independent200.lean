module

public import GLZ.Checkpoints.Row200
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 200 from (include_str ".."/".."/"data"/"probes-193-208.txt") with CompactRows.row200 using CompactRows.clipped200

end GLZ.Independent
