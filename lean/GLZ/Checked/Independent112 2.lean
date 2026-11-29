module

public import GLZCertificateRows.Row112
meta import GLZ.ReadColumns

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.Independent

glz_read_order 112 from (include_str ".."/".."/"data"/"probes-097-112.txt") with CompactRows.row112 using CompactRows.clipped112

end GLZ.Independent
