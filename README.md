# A Computer-Assisted Proof of the Gessel–Lin–Zeng Conjecture

**Author:** Ziyao Tang (唐梓耀) · [ORCID 0009-0001-8184-447X](https://orcid.org/0009-0001-8184-447X)  
**Version:** 1.0.0 · **Date:** 2026-11-28 · **DOI:** [10.5281/zenodo.24627463](https://doi.org/10.5281/zenodo.24627463)

This research preprint gives a computer-assisted proof of Conjecture 15 in Gessel, Lin, and Zeng, *Jacobi–Stirling polynomials and P-partitions*. For each $k\ge 1$ and $0\le i\le k$, the Jacobi–Stirling descent polynomial in the original normalization has only real zeros, with one simple zero at the origin and all other zeros strictly negative.

The argument analyzes all real spectral parameters for total step count $N=2k-i\ge400$, uses hyperbolicity and real stability to extract the original polynomials, and covers the finite remainder with exact integer and outward-rounded interval certificates. The original manuscript is in Chinese. This release is a preprint and awaits external peer review.

- [完整证明 / Main proof](第十三轮/Gessel–Lin–Zeng%20猜想的完整证明.md)
- [复核记录、重放命令与原始文献 / Audit, reproduction, and sources](第十三轮/复核记录与原始文献.md)
- [Barnes separation and uniform phase signs](第十三轮/负轴快波的Barnes分离恒等式.md)
- [GitHub public release](https://github.com/Tang1206cc/glz-conjecture-proof/releases/tag/v1.0.0)

Reproduction requires Python 3, `python-flint==0.9.0`, and `mpmath==1.3.0`. Run the commands listed in the audit from the extracted archive root. To validate the frozen archive, download the ZIP with the matching `SHA256SUMS.txt` and OpenTimestamps `.ots` receipt from the release.

Copyright © 2026 Ziyao Tang (唐梓耀).
