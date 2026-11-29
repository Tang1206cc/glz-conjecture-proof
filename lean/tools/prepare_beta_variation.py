"""Choose dyadic vertex brackets for the Lean Beta variation certificate.

Floating point is used to select brackets. The Lean checker verifies their
endpoint signs and every interval used in the variation estimate.
"""

from argparse import ArgumentParser
from math import floor, log1p, sqrt
from pathlib import Path


PARAMETER_STEPS = 100
TIME_SCALE = 1 << 34
ROOT_SCALE = 1 << 42
ROOT_RADIUS_TICKS = 1024


def time_ticks():
    ticks = TIME_SCALE // 256
    yield ticks
    while ticks < 2 * TIME_SCALE:
        ticks = min(2 * TIME_SCALE, ticks * 1018 // 1000)
        yield ticks


def vertex(g, t):
    station = g / (1 + sqrt(1 + g * g))
    station_log = log1p(-station * station)
    bounds = []
    for side in (-1, 1):
        inner, outer = station, float(side)
        for _ in range(51):
            middle = (inner + outer) / 2
            time = g * (station - middle) + station_log - log1p(-middle * middle)
            if time > t:
                outer = middle
            else:
                inner = middle
        center = floor((inner + outer) * ROOT_SCALE / 2)
        bounds.extend((center - ROOT_RADIUS_TICKS, center + ROOT_RADIUS_TICKS))
    return bounds


def candidate_vertices(output):
    grid = list(time_ticks())
    with output.open("w", encoding="ascii") as stream:
        for index in range(PARAMETER_STEPS + 1):
            g = 71 * index / (100 * PARAMETER_STEPS)
            for time, ticks in enumerate(grid):
                bounds = vertex(g, ticks / TIME_SCALE)
                print(index, time, ticks, *bounds, file=stream)
    print(f"Wrote {(PARAMETER_STEPS + 1) * len(grid)} candidate vertices to {output}")


def write_module(path, content):
    if path.exists():
        if path.read_text(encoding="utf-8") != content:
            raise ValueError(f"Existing module differs from the generated source: {path}")
    else:
        path.write_text(content, encoding="utf-8")


def lean_slabs(directory, mode="rational"):
    directory.mkdir(parents=True, exist_ok=True)
    checker, family, certificate, reader, soundness = {
        "rational": ("BetaSlabBounds", "BetaChecked", "BetaSlabCertificate",
                     "ReadBetaMesh", "betaVariation_of_certified_slabs"),
        "fixed": ("BetaFixedMesh", "BetaFixedChecked", "BetaFixed.SlabCertificate",
                  "ReadBetaMesh", "BetaFixed.variation_of_slabs"),
        "integer": ("BetaIntegerMesh", "BetaIntegerChecked", "BetaFixed.ReadySlabCertificate",
                    "ReadBetaIntegerMesh", "BetaFixed.variation_of_ready_slabs"),
    }[mode]
    area_proof = (
        "⟨by decide +kernel, mesh.1, mesh.2, by decide +kernel,\n"
        "    BetaFixed.meshCheck_eq.mp (by decide +kernel), by decide +kernel⟩"
        if mode == "fixed" else
        "⟨mesh.1,mesh.2,by decide +kernel,betaMeshCheck_eq.mp (by decide +kernel),by decide +kernel⟩"
    )
    for k in range(PARAMETER_STEPS):
        if mode == "integer":
            mesh = f'''private def lo : BetaInteger.StationWindow := glz_beta_station% {k}
private def hi : BetaInteger.StationWindow := glz_beta_station% {k+1}

private def mesh : BetaInteger.TickNode × List BetaInteger.TickNode :=
  glz_beta_tick_mesh% (include_str ".."/".."/"data"/"beta-variation-vertices.txt") for {k}
'''
            proof = f'''BetaInteger.slab_of_integer_mesh {k} lo hi mesh.1 mesh.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)'''
        else:
            mesh = f'''private def mesh : BetaNode × List BetaNode :=
  glz_beta_mesh% (include_str ".."/".."/"data"/"beta-variation-vertices.txt") for {k}
'''
            proof = area_proof
        write_module(directory / f"Slab{k:03}.lean", f'''module

public import GLZ.{checker}
meta import GLZ.{reader}

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

namespace GLZ.WaveNodes.{family}

{mesh}
theorem slab{k} : {certificate} {k} :=
  {proof}

end GLZ.WaveNodes.{family}
''')
    imports = "\n".join(
        f"public import GLZ.{family}.Slab{k:03}" for k in range(PARAMETER_STEPS)
    )
    cases = "\n".join(f"    · exact slab{k}" for k in range(PARAMETER_STEPS))
    write_module(directory / "All.lean", f'''module

{imports}

@[expose] public section

namespace GLZ.WaveNodes.{family}

theorem allSlabs (k : ℕ) (hk : k < {PARAMETER_STEPS}) : {certificate} k := by
  have h : ∀ j : Fin {PARAMETER_STEPS}, {certificate} j.val := by
    intro j
    fin_cases j
{cases}
  exact h ⟨k,hk⟩

theorem normalizedBetaErrorSlope_variation {{g : ℝ}} (hg : g ∈ Set.Icc (0:ℝ) (71/100)) :
    MeasureTheory.IntegrableOn (fun t => |normalizedBetaErrorSlope g t|) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0:ℝ), |normalizedBetaErrorSlope g t|) ≤ 4 :=
  {soundness} allSlabs hg

end GLZ.WaveNodes.{family}
''')
    print(f"Wrote the Lean entry points for {PARAMETER_STEPS} parameter slabs.")


def main():
    parser = ArgumentParser(description=__doc__)
    modules = parser.add_mutually_exclusive_group()
    modules.add_argument("--lean-modules", action="store_true",
                        help="Write the kernel-checking modules for the existing vertex data.")
    modules.add_argument("--lean-fixed-modules", action="store_true",
                         help="Write the fixed-point kernel-checking modules for the existing vertex data.")
    modules.add_argument("--lean-integer-modules", action="store_true",
                         help="Write modules using integer vertex checks and fixed-point areas.")
    args = parser.parse_args()
    project = Path(__file__).resolve().parents[1]
    if args.lean_integer_modules:
        lean_slabs(project / "GLZ" / "BetaIntegerChecked", mode="integer")
    elif args.lean_fixed_modules:
        lean_slabs(project / "GLZ" / "BetaFixedChecked", mode="fixed")
    elif args.lean_modules:
        lean_slabs(project / "GLZ" / "BetaChecked")
    else:
        candidate_vertices(project / "data" / "beta-variation-vertices.txt")


if __name__ == "__main__":
    main()
