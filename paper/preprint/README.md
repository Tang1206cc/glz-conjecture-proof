# English preprint

Ziyao Tang and Ming Ding, *A Computer-Assisted Proof of the Gessel–Lin–Zeng Conjecture*, 29 November 2026. The v1.2.0 archive includes this edition and its companion Lean 4 formalization. [Paper PDF](glz.pdf) · [Archive DOI](https://doi.org/10.5281/zenodo.24660096) · [Formal proof](../../lean/README.md)

To rebuild the PDF, run the following commands in this directory with pdfLaTeX from TeX Live 2025, the `lmodern` and `CJKutf8` packages, and the `gbsn` CJK font.

```sh
pdflatex -interaction=nonstopmode -halt-on-error glz.tex
pdflatex -interaction=nonstopmode -halt-on-error glz.tex
```

The `anc` directory contains the paper's code, certificate summaries, and instructions to reproduce the finite checks. [Reproduction guide](anc/REPRODUCING.txt)
