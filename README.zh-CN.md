# Gessel–Lin–Zeng 猜想的计算机辅助证明

[English](README.md) · **简体中文**

**唐梓耀（Ziyao Tang）、丁铭（Ming Ding）** · v1.2.0，2026 年 11 月 30 日 · [唐梓耀的 ORCID](https://orcid.org/0009-0001-8184-447X) · [丁铭的 ORCID](https://orcid.org/0009-0000-0977-0720)

Gessel、Lin 和 Zeng 在原论文的猜想 15 中问，固定删除数后，Jacobi–Stirling 排列的降数多项式是否只有实根。Lean 按原文定义证明了对任意 $k\ge 0$ 和 $0\le i\le k$，该多项式均只有实根。$k\ge 1$ 时原点是单根，其余根均严格为负。预印本尚待外部同行评审。[原论文第 5 节](https://arxiv.org/pdf/1201.0622) · [Lean 全阶定理](lean/GLZ/AllOrders.lean)

## 阅读证明

2026 年 11 月 29 日的 29 页英文论文包含解析附录和有限阶核验。总步数 $N=2k-i\ge 400$ 时，先对所有实谱参数下的多项式计数实根，再由双曲性和实稳定性推出原降数多项式的实根性。$N<400$ 的 40,199 列可逐列用符号计算验根。既有有限阶记录还延伸至 $k=416$。[英文论文](paper/preprint/glz.pdf) · [LaTeX 源文件与附件](paper/preprint/) · [中文证明](第十三轮/Gessel–Lin–Zeng%20猜想的完整证明.md)

| 想核查的问题 | 阅读入口 |
| --- | --- |
| 怎样从谱多项式回到原式，怎样核对有限阶证书？ | [原式归约与有限证书复核](第十三轮/原式归约与有限证书复核.md) |
| 谱多项式在正轴、负轴上的实根是怎样数出的？ | [正轴全参数证明复核](第十三轮/正轴全参数证明复核.md) · [负轴快波的 Barnes 分离恒等式](第十三轮/负轴快波的Barnes分离恒等式.md) |
| 各项估计用什么脚本复算，引用了哪些原始文献？ | [复核记录、命令与原始文献](第十三轮/复核记录与原始文献.md) |
| Lean 如何用原生成函数、有限证书和大阶谱线根数证明全阶定理？ | [Lean 工程与复核说明](lean/README.md) |

## 复核 Lean 证明

通过 [elan](https://github.com/leanprover/elan) 安装 Lean，然后从仓库根目录运行以下命令。工程锁定了 Lean 4.36.0 与 mathlib 的版本。首次构建需在 Lean 中计算有限证书，耗时和磁盘占用较大。

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

`GLZ.conjecture15` 没有附加假设。有限证明覆盖两条边界族，并由内核检查内部列的有理变号见证。对任意 $N\ge 400$ 和 $c>0$，Lean 证明谱多项式恰有 $N-1$ 个负根与 $\lfloor N/2\rfloor$ 个严格大于 $1+1/(4c)$ 的根，且全为单根。公理审计检查传递依赖是否限于 `propext`、`Classical.choice` 和 `Quot.sound`。[原生成函数](lean/GLZ/GeneratingFunction.lean) · [大阶精确根数](lean/GLZ/LargeRootCounts.lean) · [公理审计](lean/Audit.lean)

## 从小规模复算开始

在 macOS 或 Linux 上安装 Python 3 后，从仓库根目录运行以下命令。依赖版本见 [requirements.txt](requirements.txt)。

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python 第七轮/verify_negative_axis.py --through 9
python 第十三轮/verify_barnes_half_radius.py
```

第一个脚本从原始生成函数独立重建系数，并核查 **54 个多项式**，逐个多项式计数共得 **441 个互异负根**。第二个脚本用区间算术核查 Barnes 论证的误差界，其中高斯误差小于 `0.307784`。[英文复算指南](paper/REPRODUCING.md)列出主定理所需全部有限列和主要解析界的复算命令，执行范围与结果见[中文自核记录](paper/自核记录.md)。

## 引用、归档与许可

唐梓耀、丁铭（2026）。*A Computer-Assisted Proof of the Gessel–Lin–Zeng Conjecture*（Gessel–Lin–Zeng 猜想的计算机辅助证明）。v1.2.0，2026 年 11 月 30 日。[版本 DOI 10.5281/zenodo.24660096](https://doi.org/10.5281/zenodo.24660096) · [引用元数据](CITATION.cff)

新版发布页提供冻结的论文与源码 ZIP、SHA-256 清单及 OpenTimestamps 凭证。下载 ZIP 和 `SHA256SUMS.txt` 到同一目录后，运行 `shasum -a 256 -c SHA256SUMS.txt` 即可核对。[v1.2.0 发布页](https://github.com/Tang1206cc/glz-conjecture-proof/releases/tag/v1.2.0)

最早的归档包生成于署名更正之前。v1.1.0 发布了早期英文稿以及证明所需有限阶范围的完整复算结果。[v1.0.0 归档](https://doi.org/10.5281/zenodo.24627463) · [v1.1.0 发布页](https://github.com/Tang1206cc/glz-conjecture-proof/releases/tag/v1.1.0)

本仓库中两位作者的文稿、Lean 源文件、验证脚本和证书采用 MIT 许可证。[许可证](LICENSE)
