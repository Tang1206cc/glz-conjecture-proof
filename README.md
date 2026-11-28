# A Computer-Assisted Proof of the Gessel–Lin–Zeng Conjecture

**English** · [简体中文](README.zh-CN.md)

**Ziyao Tang (唐梓耀) and Ming Ding (丁铭)** · Preprint, 28 November 2026 · [Ziyao Tang’s ORCID](https://orcid.org/0009-0001-8184-447X) · [Ming Ding’s ORCID](https://orcid.org/0009-0000-0977-0720)

Gessel, Lin, and Zeng asked whether the descent polynomial for Jacobi–Stirling permutations with a fixed number of deletions has only real zeros. This preprint presents a computer-assisted proof of their Conjecture 15. For every $k\ge 1$ and $0\le i\le k$, the polynomial in the original normalization has a simple zero at the origin and all its other zeros are strictly negative. The English preprint and its Chinese technical supplements await external peer review. [Original paper, §5](https://arxiv.org/abs/1201.0622)

## Reading the proof

Read the [English manuscript](paper/glz_manuscript.pdf), [LaTeX source](paper/glz_manuscript.tex), or [Chinese proof](第十三轮/Gessel–Lin–Zeng%20猜想的完整证明.md). The proof has two parts. For total step count $N=2k-i\ge 400$, it counts roots along real spectral lines, then uses hyperbolicity and real stability to recover the descent polynomials. For $N<400$, one has $k\le 399$, and a direct sign computation covers all 40,199 columns on these diagonals. The archived finite calculation extends through $k=416$.

| To examine | Start here |
| --- | --- |
| How the original polynomials are recovered and how the finite certificates are checked | [Reduction and finite certificates](第十三轮/原式归约与有限证书复核.md) |
| How the positive and negative roots of the spectral polynomials are counted | [Positive-axis argument](第十三轮/正轴全参数证明复核.md) · [Barnes separation on the negative axis](第十三轮/负轴快波的Barnes分离恒等式.md) |
| Which scripts reproduce the bounds and which sources the proof uses | [Verification commands and references](第十三轮/复核记录与原始文献.md) |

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

Ziyao Tang and Ming Ding (2026). *A Computer-Assisted Proof of the Gessel–Lin–Zeng Conjecture*. Revised English preprint, 28 November 2026. [Citation metadata](CITATION.cff)

The earlier research notes and verification data have their own archive identifier. [DOI 10.5281/zenodo.24627463](https://doi.org/10.5281/zenodo.24627463)

The [v1.0.0 release](https://github.com/Tang1206cc/glz-conjecture-proof/releases/tag/v1.0.0) includes the frozen ZIP, its SHA-256 manifest and its OpenTimestamps receipt. The ZIP predates the authorship correction. To check the download, place the ZIP and `SHA256SUMS.txt` in the same directory and run `shasum -a 256 -c SHA256SUMS.txt`.

The authors license the manuscript, verification scripts and certificates in this repository under the [MIT License](LICENSE).
