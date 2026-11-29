module

public import GLZ.BetaIntegerMesh
meta import GLZ.ReadBetaIntegerMesh

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.WaveNodes.BetaIntegerChecked

private def lo : BetaInteger.StationWindow := glz_beta_station% 99
private def hi : BetaInteger.StationWindow := glz_beta_station% 100

private def mesh : BetaInteger.TickNode × List BetaInteger.TickNode :=
  glz_beta_tick_mesh% (include_str ".."/".."/"data"/"beta-variation-vertices.txt") for 99

theorem slab99 : BetaFixed.ReadySlabCertificate 99 :=
  BetaInteger.slab_of_integer_mesh 99 lo hi mesh.1 mesh.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end GLZ.WaveNodes.BetaIntegerChecked
