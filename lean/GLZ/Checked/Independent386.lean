module

public import GLZ.Checkpoints.Row386
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 386 from (include_str ".."/".."/"data"/"probes-385-398.txt") with CompactRows.row386 using CompactRows.clipped386

end GLZ.Independent
