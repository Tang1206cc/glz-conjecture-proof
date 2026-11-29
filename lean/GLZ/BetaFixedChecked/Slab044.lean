module

public import GLZ.BetaFixedMesh
meta import GLZ.ReadBetaMesh

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.WaveNodes.BetaFixedChecked

private def mesh : BetaNode × List BetaNode :=
  glz_beta_mesh% (include_str ".."/".."/"data"/"beta-variation-vertices.txt") for 44

theorem slab44 : BetaFixed.SlabCertificate 44 :=
  ⟨by decide +kernel, mesh.1, mesh.2, by decide +kernel,
    BetaFixed.meshCheck_eq.mp (by decide +kernel), by decide +kernel⟩

end GLZ.WaveNodes.BetaFixedChecked
