module

public import GLZ.Checkpoints.Row169
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 169 from (include_str ".."/".."/"data"/"probes-161-176.txt") with CompactRows.row169 using CompactRows.clipped169

end GLZ.Independent
