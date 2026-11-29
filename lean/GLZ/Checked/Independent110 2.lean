module

public import GLZCertificateRows.Row110
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 110 from (include_str ".."/".."/"data"/"probes-097-112.txt") with CompactRows.row110 using CompactRows.clipped110

end GLZ.Independent
