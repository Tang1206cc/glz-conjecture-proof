module

public import GLZ.Checkpoints.Row364
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 364 from (include_str ".."/".."/"data"/"probes-353-368.txt") with CompactRows.row364 using CompactRows.clipped364

end GLZ.Independent
