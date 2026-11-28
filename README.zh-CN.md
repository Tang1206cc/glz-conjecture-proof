# Gessel–Lin–Zeng 猜想的计算机辅助证明

[English](README.md) · **简体中文**

**唐梓耀（Ziyao Tang）、丁铭（Ming Ding）** · 预印本，2026 年 11 月 28 日 · [唐梓耀的 ORCID](https://orcid.org/0009-0001-8184-447X) · [丁铭的 ORCID](https://orcid.org/0009-0000-0977-0720)

Gessel、Lin 和 Zeng 在原论文的猜想 15 中问，固定删除数后，Jacobi–Stirling 排列的降数多项式是否仍然只有实根。本预印本给出一份计算机辅助证明。对任意 $k\ge 1$ 和 $0\le i\le k$，按原文定义得到的多项式在原点有一个单根，其余根均严格为负。英文论文和中文技术证明尚待外部同行评审。[原论文第 5 节](https://arxiv.org/abs/1201.0622)

## 阅读证明

可阅读[英文论文](paper/glz_manuscript.pdf)、[LaTeX 源文件](paper/glz_manuscript.tex)或[中文证明](第十三轮/Gessel–Lin–Zeng%20猜想的完整证明.md)。论证分两部分。总步数 $N=2k-i\ge 400$ 时，先对所有实谱参数下的多项式逐一计数实根，再由双曲性和实稳定性推出原降数多项式的实根性。$N<400$ 时必有 $k\le 399$，这些对角线上的 40,199 列可逐列直接验根。既有有限阶记录还延伸至 $k=416$。

| 想核查的问题 | 阅读入口 |
| --- | --- |
| 怎样从谱多项式回到原式，怎样核对有限阶证书？ | [原式归约与有限证书复核](第十三轮/原式归约与有限证书复核.md) |
| 谱多项式在正轴、负轴上的实根是怎样数出的？ | [正轴全参数证明复核](第十三轮/正轴全参数证明复核.md) · [负轴快波的 Barnes 分离恒等式](第十三轮/负轴快波的Barnes分离恒等式.md) |
| 各项估计用什么脚本复算，引用了哪些原始文献？ | [复核记录、命令与原始文献](第十三轮/复核记录与原始文献.md) |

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

唐梓耀、丁铭（2026）。*A Computer-Assisted Proof of the Gessel–Lin–Zeng Conjecture*（Gessel–Lin–Zeng 猜想的计算机辅助证明）。英文预印本，2026 年 11 月 28 日修订。[双作者引用元数据](CITATION.cff)

此前归档的研究笔记与验证数据有独立的版本标识。[DOI 10.5281/zenodo.24627463](https://doi.org/10.5281/zenodo.24627463)

[v1.0.0 首发页](https://github.com/Tang1206cc/glz-conjecture-proof/releases/tag/v1.0.0)提供冻结 ZIP、SHA-256 校验清单及 OpenTimestamps 时间戳回执。ZIP 生成于本次署名更正之前。下载后，将 ZIP 和 `SHA256SUMS.txt` 放在同一目录，运行 `shasum -a 256 -c SHA256SUMS.txt` 即可核对文件。

本仓库中两位作者的文稿、验证脚本和证书采用 [MIT 许可证](LICENSE)。
