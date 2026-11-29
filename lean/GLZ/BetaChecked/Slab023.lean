module

public import GLZ.BetaSlabBounds
meta import GLZ.ReadBetaMesh

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.WaveNodes.BetaChecked

private def mesh : BetaNode × List BetaNode :=
  glz_beta_mesh% (include_str ".."/".."/"data"/"beta-variation-vertices.txt") for 23

theorem slab23 : BetaSlabCertificate 23 :=
  ⟨mesh.1,mesh.2,by decide +kernel,betaMeshCheck_eq.mp (by decide +kernel),by decide +kernel⟩

end GLZ.WaveNodes.BetaChecked
