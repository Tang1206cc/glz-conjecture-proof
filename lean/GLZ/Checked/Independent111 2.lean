module

public import GLZCertificateRows.Row111
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 111 from (include_str ".."/".."/"data"/"probes-097-112.txt") with CompactRows.row111 using CompactRows.clipped111

end GLZ.Independent
