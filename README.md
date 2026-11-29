# A Computer-Assisted Proof of the Gessel–Lin–Zeng Conjecture

**English** · [简体中文](README.zh-CN.md)

**Ziyao Tang (唐梓耀) and Ming Ding (丁铭)** · v1.2.0, 30 November 2026 · [Ziyao Tang’s ORCID](https://orcid.org/0009-0001-8184-447X) · [Ming Ding’s ORCID](https://orcid.org/0009-0000-0977-0720)

Gessel, Lin, and Zeng asked whether the descent polynomial for Jacobi–Stirling permutations with a fixed number of deletions has only real zeros. For all $k\ge 0$ and $0\le i\le k$, Lean proves their Conjecture 15 in the original normalization. For $k\ge 1$, the polynomial has a simple zero at the origin and all its other zeros are strictly negative. The preprint awaits external peer review. [Original paper, §5](https://arxiv.org/pdf/1201.0622) · [Lean theorem](lean/GLZ/AllOrders.lean)

## Reading the proof

The 29-page English manuscript dated 29 November 2026 includes the analytic appendices and finite verification. It counts roots along real spectral lines for $N=2k-i\ge 400$, then uses hyperbolicity and real stability to recover the descent polynomials. A direct sign computation covers all 40,199 columns with $N<400$. The archived finite calculation extends through $k=416$. [English manuscript](paper/preprint/glz.pdf) · [LaTeX source and supplements](paper/preprint/) · [Chinese proof](第十三轮/Gessel–Lin–Zeng%20猜想的完整证明.md)

| To examine | Start here |
| --- | --- |
| How the original polynomials are recovered and how the finite certificates are checked | [Reduction and finite certificates](第十三轮/原式归约与有限证书复核.md) |
| How the positive and negative roots of the spectral polynomials are counted | [Positive-axis argument](第十三轮/正轴全参数证明复核.md) · [Barnes separation on the negative axis](第十三轮/负轴快波的Barnes分离恒等式.md) |
| Which scripts reproduce the bounds and which sources the proof uses | [Verification commands and references](第十三轮/复核记录与原始文献.md) |
| How the original generating function, the finite certificates and the full spectral root counts yield the theorem in Lean | [Lean project and verification instructions](lean/README.md) |

## Verify the Lean proof

Install Lean with [elan](https://github.com/leanprover/elan) and run the following from the repository root. The project pins Lean 4.36.0 and mathlib. The first build evaluates the finite certificates in Lean and can take substantial time and disk space.

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

`GLZ.conjecture15` has no additional hypotheses. The finite proof uses the two boundary families and kernel-checked rational sign witnesses for the interior columns. For $N\ge 400$ and $c>0$, Lean proves that the spectral polynomial has exactly $N-1$ negative roots and $\lfloor N/2\rfloor$ roots beyond $1+1/(4c)$, all simple. The project audit checks transitive dependencies against `propext`, `Classical.choice`, and `Quot.sound`. [Original generating function](lean/GLZ/GeneratingFunction.lean) · [Exact spectral root counts](lean/GLZ/LargeRootCounts.lean) · [Axiom audit](lean/Audit.lean)

## Reproduce a small case

From the repository root, run the following in a macOS or Linux shell with Python 3. The dependencies are pinned in [requirements.txt](requirements.txt).

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python 第七轮/verify_negative_axis.py --through 9
python 第十三轮/verify_barnes_half_radius.py
```

The first script reconstructs coefficients from the defining generating function and checks **54 polynomials** with **441 distinct negative roots** counted across them. The second checks the interval bounds in the Barnes argument, including a Gaussian error below `0.307784`. The [English reproduction guide](paper/REPRODUCING.md) gives commands for every finite case needed by the theorem, the interval bounds and the diagnostic checks.

## Citation, archive and license

Ziyao Tang and Ming Ding (2026). *A Computer-Assisted Proof of the Gessel–Lin–Zeng Conjecture*. Version 1.2.0, 30 November 2026. [Version DOI 10.5281/zenodo.24660096](https://doi.org/10.5281/zenodo.24660096) · [Citation metadata](CITATION.cff)

The release contains the frozen source and paper archive, its SHA-256 manifest and its OpenTimestamps receipt. Place the ZIP and `SHA256SUMS.txt` in the same directory and run `shasum -a 256 -c SHA256SUMS.txt` to check the download. [v1.2.0 release](https://github.com/Tang1206cc/glz-conjecture-proof/releases/tag/v1.2.0)

The original archive predates the authorship correction. Version 1.1.0 introduced the earlier English manuscript and a complete replay of the finite range needed by the proof. [v1.0.0 archive](https://doi.org/10.5281/zenodo.24627463) · [v1.1.0 release](https://github.com/Tang1206cc/glz-conjecture-proof/releases/tag/v1.1.0)

The authors license the manuscript, Lean sources, verification scripts and certificates under the MIT License. [License](LICENSE)
