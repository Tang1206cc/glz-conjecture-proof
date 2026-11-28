# Reproducing the GLZ preprint

Ziyao Tang (唐梓耀) and Ming Ding (丁铭), revised 28 November 2026. Section 5 of the [manuscript](glz_manuscript.pdf) gives the mathematical acceptance criteria. The steps below run from the repository root. The supplement identifiers match Appendix B.

## Environment

The calculations use Python 3, python-flint 0.9.0 and mpmath 1.3.0. The internal replay used Python 3.14.6 on macOS. Run with Python assertions enabled. The default finite verifier uses one process. On macOS or Linux, the command below splits each row across forked workers.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python -c 'import sys, flint, mpmath; print(flint.__version__, mpmath.__version__); sys.exit(0 if __debug__ else "Enable assertions")'
out=$(mktemp -d)
```

## Check the definitions

```sh
python paper/check_manuscript.py
```

This enumerates all 3,651 words satisfying the Jacobi–Stirling restriction for orders 1 through 3. It independently recovers coefficients from the original node product through order 12 and counts 1,002 negative roots by rational Sturm chains. It compares 60 spectral substitutions coefficient by coefficient and checks the index and totals of all eleven archived finite reports.

## Regenerate the finite part of the theorem

```sh
python 第七轮/verify_negative_axis.py --through 64 > "$out/rows1-64.json"
python paper/replay_finite_remainder.py --workers 4
```

The first command isolates roots by integer subdivision. The second uses directed interval signs to count roots in every higher-order column with $N=2k-i<400$. An unsuccessful normalization, ambiguous root count or discrepancy between the order and diagonal totals terminates the calculation with an error. The output for the second command ends with

```text
Arb replay: 38,055 columns, 10,511,165 distinct negative roots.
Including the integer segment: 40,199 columns, 10,646,301 roots.
```

To reproduce the larger **archived extension** as well, retain the first command and run the original verifier below. It generates every column through order 416. Each archived SHA-256 sign digest identifies the ordered row output. The mathematical test is the number of certified sign changes in each column.

```sh
python 第七轮/verify_real_root_signs.py --first 65 --through 416 --adaptive --workers 4 --output "$out/rows65-416.json"
```

## Check the analytic bounds

```sh
python 第十一轮/verify_effective_airy_turn.py
python 第十一轮/verify_effective_positive_saddle.py
python 第十二轮/verify_negative_common_beta.py
python 第十二轮/verify_negative_gamma_bounds.py
python 第十三轮/verify_barnes_half_radius.py
```

These programs bound the constants and parameter cells specified in the proofs. To also test the near-origin sign convention and the root counts on ten individual positive-parameter spectral lines, run

```sh
python 第十二轮/verify_poisson_negative_brackets.py
python 第十三轮/verify_barnes_residual.py --root-counts
```

The expected numbers of sign-change intervals are 485 and 5,995, respectively. The [verification transcript](verification.txt) records the runs for this revision. The statements for every real parameter use the analytic derivations below.

## Technical supplements

The package includes the Chinese derivations linked from Appendix B, including their relative cross-references. Its copy of N6 repairs display delimiters and alignment breaks. The PDF links identify the source revision used for the formulas.

| Appendix B | Local files |
| --- | --- |
| G | [Two-velocity residue formula, section 1](../第七轮/33-内部密度小模负轴的真实双波.md) · [Normalization of the spectral polynomial](../第八轮/08-正谱参数在负轴上的唯一主波.md) |
| N1 | [Dominant monomial on the small circles](../第十轮/全正谱参数的显式近零根编号.md) |
| N2 | [Interpolation, odd-order cancellation and frequency tail](../第十二轮/全正谱参数的近零Poisson显式拼接.md) |
| N3 | [Common transform and bounded variation](../第十二轮/负轴左半时间窗的共用Beta判号.md) · [Interval verifier](../第十二轮/verify_negative_common_beta.py) |
| N4 | [Inverse density on complex rays](../第十二轮/共用Beta密度的显式复扇形界.md) · [Two-wave projection and low tail](../第十二轮/负轴右半时间窗的双波投影.md) |
| N5 | [Reflected common action](../第十二轮/负轴大模区的统一Gamma判号.md) · [Inverse branches, Jacobian and half-radius extension](../第十二轮/负轴大模区的精确鞍点射线.md) · [Sector-cell verifier](../第十二轮/verify_negative_gamma_bounds.py) |
| N6 | [Connection, contour rotation and estimates to half-radius](../第十三轮/负轴快波的Barnes分离恒等式.md) · [Interval constants](../第十三轮/verify_barnes_half_radius.py) |
| I | [Node reversal and double gamma expectation, sections 1 and 5](../第九轮/负轴大模长端的Gamma极限.md) · [Positive-axis continuation of the reflected integral](../第九轮/正轴振荡区与外端连接.md) |
| P0 | [Path expansion and spectral radius](../第七轮/56-正参数对角的负根支撑.md) |
| P1 | [Bessel integral and Airy remainder estimates](../第十一轮/正轴Bessel积分与有效Airy判号.md) · [Airy interval verifier](../第十一轮/verify_effective_airy_turn.py) |
| P2 | [Exact saddle inversion and overlap with the Airy probes](../第十一轮/正轴鞍点精确反演与有效拼接.md) · [Saddle interval verifier](../第十一轮/verify_effective_positive_saddle.py) |
| F | [Exact subdivision](../第七轮/verify_negative_axis.py) · [Sign-variation verifier](../第七轮/verify_real_root_signs.py) · [Index of all eleven row files](../第十三轮/原式归约与有限证书复核.md) · [Replay commands](../第十三轮/复核记录与原始文献.md) |

## Build the manuscript

Compile the [LaTeX source](glz_manuscript.tex) with Tectonic and either Songti SC or Noto Serif CJK SC for the Chinese author names. The supplied PDF was typeset with Tectonic 0.17.0.

```sh
tectonic --outdir paper paper/glz_manuscript.tex
```

The repository and manuscript use the [MIT license](../LICENSE). The DOI for v1.0.0 identifies the earlier research notes, code and row summaries. The citation for this English revision is in the [citation metadata](../CITATION.cff).
