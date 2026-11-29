# Gessel–Lin–Zeng 猜想的 Lean 4 形式化

**全阶定理**　Lean 已证明 Gessel–Lin–Zeng 猜想 15。对每个 $k\ge0$ 和 $0\le i\le k$，分子 $A_{k,i}$ 的全部复根均为实数。有限区间 $N<400$ 的 39,481 个附加内部列证书已全部通过内核。对每个 $N\ge400$ 和 $c>0$，谱线恰有 $N-1$ 个负根和 $\lfloor N/2\rfloor$ 个严格位于转折点右侧的根，且所有根均为单根。[全阶定理](GLZ/AllOrders.lean) · [大阶精确根数](GLZ/LargeRootCounts.lean)

## 对象与下标

`GLZ.jacobiStirling n m` 是带多项式参数的第二类 Jacobi–Stirling 数。`GLZ.A k i` 是原论文猜想 15 中的分子，其中 $k$ 为阶数，$i$ 为删除数。对 $0\le i\le k$，已证明形式幂级数恒等式

$$
(1-x)^{3k-i+1}\sum_{m\ge0}[z^i]\operatorname{JS}(m+k,m;z)x^m=A_{k,i}(x).
$$

内部下标 $h=k-i$ 表示保留数，可以同 $i$ 独立取值。谱线对角线下标为 $N=2h+i=2k-i$。$k=0$ 时分子为 1。$k>0$ 时，分子的次数为 $N$，常数项为 0，一次项系数为 $\binom{k}{i}$。`GLZ.RealRooted` 要求整数多项式的每个复零点都有零虚部。[原论文，第 5 节](https://people.brandeis.edu/~gessel/homepage/papers/Jac-Stir.pdf)

| 检查内容 | Lean 声明 |
| --- | --- |
| Gessel–Lin–Zeng 猜想 15 对所有阶数成立 | [conjecture15](GLZ/AllOrders.lean) |
| 原始生成函数与插入递推相符 | [A_generating_function](GLZ/GeneratingFunction.lean) |
| 次数、各项非负和复数域上的零根重数 | [numerator_shape、numerator_natDegree](GLZ/Numerator.lean) · [A_zero_simple](GLZ/Diagonal.lean) |
| 任意阶数的两条边界列 $i=0,k$ | [all_retained、all_deleted](GLZ/Roots.lean) |
| 谱多项式与同一对角线上的原始生成函数相符 | [pencil_generating_function](GLZ/Diagonal.lean) |
| 对每个实参数，原始节点在总步数方向满足二阶微分递推 | [diagonalSeries_recurrence](GLZ/SpectralRecurrence.lean) |
| $s=(1-x)^{-1}$ 换元后的多项式递推及清除分母后的恒等式 | [mobiusPair_series、mobiusPair_eval](GLZ/Mobius.lean) |
| 任意 $N\ge1$ 和 $c\le0$ 的谱线多项式均只有实根 | [pencil_negative_splits](GLZ/Negative.lean) · [pencil_nonpos_splits](GLZ/Assembly.lean) |
| 限制到每条实谱线后的实根性推出每个原始分子的实根性 | [realRooted_of_pencils](GLZ/Extraction.lean) |
| 谱参数非零时的精确次数，以及对每个 $c>0$ 在 $0\le x\le 1+1/(4c)$ 上的严格正性 | [pencil_degree、pencil_pos_through_turn](GLZ/Assembly.lean) · [转折点的证明](GLZ/PositiveEdge.lean) |
| 所有 $c\ge0$ 和 $N\ge2$ 至少有一个负根。对 $c>0$ 和奇数 $N\ge3$ 至少有两个不同的负根 | [负轴振荡](GLZ/Oscillation.lean) |
| 每个固定 $N\ge1$，在某个 $\lvert c\rvert<\varepsilon_N$ 内有 $N-1$ 个不同的负根 | [零参数附近的完整负轴下界](GLZ/SmallParameter.lean) |
| 对所有 $c\ge0$，当 $N\ge(K+1)(2K+3)(K+3)$ 时至少有 $K$ 个互异负根，特别是 $N\ge400$ 时至少四个 | [原始节点的 Stirling 上界](GLZ/NodeBounds.lean) · [显式门槛](GLZ/QuantitativeOscillation.lean) |
| 每个固定 $N\ge1$ 都存在 $C_N>0$，使 $c>C_N$ 时转折点右侧有 $\lfloor N/2\rfloor$ 个互异实根 | [Jacobi 微分方程与截面](GLZ/JacobiSection.lean) · [谱线的根数](GLZ/LargeParameter.lean) |
| 每个固定的偶数 $N\ge2$，当正谱参数充分大时，同时取得全部 $N-1$ 个负根与 $N/2$ 个转折点右侧的根 | [偶数阶谱递推的极限](GLZ/EvenLimit.lean) |
| $N\ge400$ 的负轴取样半径严格递增，两组半径在分界点严格分离 | [相位反函数](GLZ/NegativeClock.lean) · [取样半径和变号归约](GLZ/NegativeRadii.lean) |
| 对所有 $N\ge400$、$c>0$，负轴最靠近零的一批取样点严格交替变号，给出至少 $\lfloor\sqrt N/2\rfloor-1$ 个互异负根 | [双速度振幅估计与初段根数](GLZ/FirstProbeSigns.lean) |
| 负轴近零区的首谐波相位偏差小于 0.004 弧度，高奇次幂权重和至多为首项的 $1/600$ | [相位偏差](GLZ/PoissonPhase.lean) · [幂权重](GLZ/PoissonWeights.lean) |
| $\lvert x\rvert>1$ 时谱线的反演级数收敛，其节点系数有精确的 Gamma 乘积与 Euler 积分表示 | [反演级数](GLZ/ReflectedSeries.lean) · [节点反转](GLZ/ReflectedCoefficients.lean) · [Gamma 乘积与积分](GLZ/ExteriorGamma.lean) |
| 正轴 Airy 坐标与鞍点相位分别唯一确定取样点。对 $N\ge400$，第四个有理 Airy 点严格先于第一鞍点。相应检验点的严格符号足以推出完整右侧根数 | [相位单调性](GLZ/SaddlePhase.lean) · [取样与异号归约](GLZ/PositiveRadii.lean) · [相位分界](GLZ/AiryPhaseGap.lean) |
| 原始离散节点具有精确的双速度部分分式展开；在 $r\ge0$、$r e^{1+r}<1$ 时，其绝对收敛和等于谱线求值的生成函数 | [有限节点留数](GLZ/WaveWeights.lean) · [带符号的谱线恒等式](GLZ/WaveSeries.lean) |
| 双速度留数振幅在正整数上的 Gamma 与超几何展开，以及对应的 Beta 积分恒等式 | [Gamma 振幅](GLZ/WaveGamma.lean) · [Beta 积分](GLZ/WaveBeta.lean) |
| 用带半周期调制的 Gamma 模型推导精确的奇频 Poisson 求和 | [Gamma 的 Laplace 变换](GLZ/GammaLaplace.lean) · [Poisson 求和](GLZ/AlternatingPoisson.lean) |
| 复 Gamma 函数的 Binet 积分公式及双速度插值的精确归一化 | [Binet 积分](GLZ/Binet.lean) · [归一化振幅](GLZ/WaveNormalized.lean) · [精确 Beta 归一](GLZ/BetaAmplitude.lean) · [共用中心化积分](GLZ/BetaCenter.lean) · [时钟为负时的 Fourier 恒等式](GLZ/BetaFourier.lean) |
| 四个有理转折坐标上的 Airy 围道积分严格交替变号，级数给出显式幅值下界，并证得二阶微分方程、两个初值的有理区间和正半轴上的能量界 | [围道积分与级数恒等式](GLZ/AiryRay.lean) · [级数尾界与有理数检验](GLZ/AirySeries.lean) · [微分方程](GLZ/AiryODE.lean) · [初值界](GLZ/AiryInitial.lean) · [能量界](GLZ/AiryEnergy.lean) |
| 谱线的双速度留数和化为精确的奇频 Fourier 级数，复尺度换元由解析延拓得到 | [带权 Laplace 积分](GLZ/WeightedLaplace.lean) · [双速度 Fourier 表示](GLZ/WaveFourier.lean) |
| 负轴近零区可按共轭成对合并 Fourier 频率。首频的归一振幅误差由 Gamma 逆矩、指数矩和左尾界控制 | [共轭合并](GLZ/WaveModePair.lean) · [相位与模长](GLZ/WaveCarrier.lean) · [振幅误差](GLZ/PoissonAmplitude.lean) |
| 对所有 $N\ge400$、$c>0$，负轴近零 Fourier 窗的整数相位点严格交替变号。与初段拼接后，负根数至少为 $\max(\lfloor\sqrt{N}/2\rfloor,J_N)-1$，其中 $J_N=\lfloor(N+1/2)\arctan(\pi/\log(16N))/\pi\rfloor$ | [两支合并](GLZ/WaveCombination.lean) · [奇数阶相消](GLZ/PoissonOddSign.lean) · [根数](GLZ/NegativeFourierPrefix.lean) |
| 负轴共用 Beta 变换具有精确的实 Laplace 密度。两反支的导数公式及主项满足振幅界时的投影余量已证 | [实密度](GLZ/BetaDensityLaplace.lean) · [密度导数](GLZ/BetaDensity.lean) · [投影余量](GLZ/BetaProjection.lean) |
| 正轴反演的倒 Gamma 因子具有全平面增长界，正轴 Gamma 权的对数斜率介于零与 $1/2$ 之间 | [全平面增长界](GLZ/ReciprocalGamma.lean) · [双 Gamma 圆周主控](GLZ/DoubleGammaKernel.lean) · [外端双 Gamma 反演](GLZ/ExteriorIntegral.lean) · [正轴的两项反射](GLZ/ExteriorReflectionIntegral.lean) · [Laplace 旋转](GLZ/PositiveRay.lean) · [Gamma 权](GLZ/PositiveGammaWeight.lean) |
| 对所有转折点右侧的坐标，谱线等于正系数乘 Schläfli 围道积分的虚部。Cauchy 变形经复尺度的解析延拓接到整个区间 | [整个区间的精确投影](GLZ/PositiveExteriorProjection.lean) · [Schläfli 核和实 Gamma 权](GLZ/PositiveKernel.lean) |
| 负轴共用 Beta 密度在驻点附近的两反支与同一个解析反函数相符。Cauchy 系数上界和三次项的精确值已证 | [两支的密度公式](GLZ/BetaLocalDensityFormula.lean) · [Cauchy 界](GLZ/BetaCauchyCoefficients.lean) · [三次系数](GLZ/BetaInverseJets.lean) |
| 密度减去首项后，局部总变差至多为 $39/80$。全域总变差控制半阶 Gamma 模型的相对误差，允许纯虚 Laplace 参数 | [局部总变差](GLZ/BetaLocalVariation.lean) · [闭右半平面误差](GLZ/BetaLaplaceBoundary.lean) |
| 正轴反射支可单独旋转。四个 Airy 检验点的归一化围道主值有严格幅值下界 $0.337$，Schläfli 核的逐点积分误差有显式上界 | [反射支](GLZ/PositiveReflectedBranch.lean) · [主值下界](GLZ/AiryEnergy.lean) · [围道误差](GLZ/AiryIntegratedComparison.lean) |
| 负轴共用 Beta 展开的 Fourier 模态可逐项旋转。正轴的 Airy 主项具有乘权 Taylor 界，径向 Gamma 分布的中心矩与乘权分数阶矩具有统一上界 | [Fourier 旋转](GLZ/BetaRotatedModes.lean) · [Airy 余项](GLZ/AiryWeightedTaylor.lean) · [Gamma 集中界](GLZ/GammaTurningConcentration.lean) · [Gamma 权矩](GLZ/GammaWeightAverages.lean) |
| 当 $c>0$ 且 $\lfloor N/2\rfloor$ 为奇数时，转折点右侧至少有一个根 | [pencil_root_beyond_turn_of_odd](GLZ/Assembly.lean) |
| 负轴逐模配对具有精确的半阶相位因子，Gamma 径向积分的低端尾界显式保留慢支的相消尺度所需的逆二次幂 | [逐模配对](GLZ/BetaPairIntegral.lean) · [Gamma 尾界](GLZ/GammaRadialTail.lean) |
| Beta 总变差的整数证书可从驻点包围、逆支端点和定点积分界组装。正轴转折区的反射支归一误差至多为 $0.001$ | [Beta 整数组装](GLZ/BetaIntegerMesh.lean) · [反射支误差](GLZ/AiryReflectionMoment.lean) |
| 对 $N\ge400$ 和 $c>0$，正轴转折点后的四个 Airy 探针给出四个互不相交的变号区间，每个区间内均有实根 | [Airy 探针符号](GLZ/PositiveAirySigns.lean) · [四个实根](GLZ/PositiveAiryCoverage.lean) |
| 对 $N\ge400$ 和 $c>0$，Airy 区间、鞍点变号和远端首项合计给出转折点右侧的 $\lfloor N/2\rfloor$ 个互异实根 | [正轴根数下界](GLZ/PositiveSaddleCoverage.lean) |
| 对每个 $N\ge400$、$c>0$，谱线恰有 $N-1$ 个负根和 $\lfloor N/2\rfloor$ 个转折点右侧的根，且全体根互异 | [大阶谱线精确计数](GLZ/LargeRootCounts.lean) · [次数与根数](GLZ/Assembly.lean) |
| 负轴时钟为负的探针由初段、Poisson 窗和 Beta 左窗覆盖。Beta 左窗密度总变差的 100 段整数证书均通过 Lean，并推出统一上界 4 | [左窗拼接](GLZ/NegativeLeftCoverage.lean) · [Beta 变差界](GLZ/BetaIntegerChecked/All.lean) |
| 对任意正半径，负轴谱线值等于两支虚轴积分的精确线性组合 | [双波恒等式](GLZ/BetaImaginaryContinuation.lean) |
| 负轴 Beta 密度可延拓至复扇形，并与局部逆密度接合。局部密度有显式四阶余项界，Laplace 积分在收敛区内可换射线 | [扇形密度](GLZ/BetaSectorDensity.lean) · [局部误差](GLZ/BetaScaledDensityError.lean) · [换射线](GLZ/BetaSectorLaplace.lean) |
| 第一象限内两支负轴波可分离出 Barnes 鞍点积分。原始 Beta 波与 Barnes 波在虚轴上的取值相符 | [分离恒等式](GLZ/BarnesCore.lean) · [虚轴边值](GLZ/BarnesBetaBridge.lean) |
| Barnes 鞍点积分在虚轴上的连续边值具有显式模长上界。双支分离留下一个绝对可积的慢支校正项 | [鞍点边值](GLZ/BarnesSaddleBoundary.lean) · [慢支校正](GLZ/BarnesCorrection.lean) |
| 正轴 Schläfli 积分可变形到鞍点的两支射线，且主积分和反射积分具有单位速率的 Gamma 积分形式。主积分投影下界和反射积分上界在相应的点态假设下成立 | [轮廓变形](GLZ/SaddleContourDeform.lean) · [双重积分](GLZ/SaddleUnitRateRepresentation.lean) · [主积分](GLZ/SaddleRadialProjection.lean) · [反射积分](GLZ/SaddleReflectedProjection.lean) |
| 负轴时钟在 $[0,1]$ 的探针严格交替变号。时钟至少为 $1$ 且 $r\le a/2$ 的探针由 Barnes 主支的投影下界和慢支校正界给出严格判号 | [Beta 右窗判号](GLZ/BetaRightSign.lean) · [Barnes 区间判号](GLZ/BarnesSaddleSign.lean) |
| 负轴大模区的双 Gamma 反射积分恒等式延拓到 $r\ge a/2$ 且时钟 $h_a(r)\ge1$ 的范围。两支可转到同一条射线，写成共用 Gamma 权重的精确奇偶组合 | [实解析延拓](GLZ/ExteriorRealContinuation.lean) · [共用射线](GLZ/ExteriorRadialPair.lean) |
| 大模区共用射线上速率差的实部有正下界，Gamma 比值的对数在小半径保留奇阶相消所需的尺度 | [射线几何](GLZ/ExteriorRayGeometry.lean) · [Binet 积分的尺度界](GLZ/BinetScaleSector.lean) |
| Barnes 鞍点的旋转局部误差、Gamma 权重的一阶矩和低半径的逆二次矩界 | [旋转局部误差](GLZ/BarnesRotatedLocalEstimate.lean) · [Gamma 矩与尾界](GLZ/GammaRadialTwoThirds.lean) |
| 大模区双支归一振幅的 Gamma 积分具有严格正的实部。对时钟至少为 $1$ 且 $r\ge a/2$ 的负轴探针，谱线严格交替变号 | [旋转误差界](GLZ/BarnesRotatedGaussian.lean) · [径向投影](GLZ/ExteriorGammaProjection.lean) · [大模区判号](GLZ/ExteriorProbeSign.lean) |
| 全部 $2k-i<400$ 的内部列具有实单根，逐阶证书覆盖至第 398 阶 | [已验收列](GLZ/CurrentRange.lean) · [倒数坐标和取整误差](GLZ/Grid.lean) |
| 有理端点的严格异号给出互异实根，证书覆盖每个 $k\le16$ 和 $i\le k$ | [roots_of_check](GLZ/Certificates.lean) · [roots_through_16](GLZ/Finite.lean) |
| 由任意一列的实根性得到原证明稿所述的根位置 | [root_location_of_realRooted](GLZ/Assembly.lean) |

谱线提取的 Lean 证明采用一元方法。固定上半平面的 $z$，让横坐标从 1 沿线段走到 $z$。所有实谱线的假设排除了标记多项式沿途出现实零点的可能。根的连续性估计保证零点始终处于下半平面，随后对标记变量应用 Gauss–Lucas 定理，得到每个系数在 $z$ 处非零。取极限时允许次数下降。[半平面估计](GLZ/HalfPlane.lean) · [谱线提取](GLZ/Extraction.lean)

负谱参数的证明在 $s$ 平面同时跟踪两个实多项式。导数的根受 Gauss–Lucas 定理控制，再沿连续多项式族证明所需的上半平面排除条件。平移基点到负实轴允许两多项式有公共根。[半平面引理](GLZ/Stieltjes.lean) · [负参数归纳](GLZ/Negative.lean)

正谱参数采用系数递推证明转折点处的严格符号。令 $t=-s-4c$，把换元后的两个多项式写成 $F=-f$ 与 $H=f-2g$。递推保持 $F,H$ 的各系数非负，并使 $F$ 的常数项和一次项严格为正。这给出整个 $1<x\le 1+1/(4c)$ 上的严格符号。[正参数转折区间](GLZ/PositiveEdge.lean)

## 全称定理与有限证书

`GLZ.conjecture15` 证明命题 `GLZ.Conjecture15`。两条边界族由 `all_retained` 和 `all_deleted` 覆盖。内部列按对角线阶数 $N=2k-i$ 分解，$N<400$ 由有限证书覆盖，$N\ge400$ 由谱线根数与系数提取定理覆盖。[全阶定理](GLZ/AllOrders.lean) · [组装定理](GLZ/Remaining.lean) · [谱线精确计数](GLZ/LargeRootCounts.lean)

$N<400$、$k>16$、$0<i<k$ 的 39,481 列均保存了有理取样见证，并通过 Lean 内核验收。独立 GMP 整数重放接受 10,525,379 个严格变号区间。内部列的下标满足 $N\ge k+1$，所以有限区间中的内部列至多到第 398 阶。[证书数据](data/) · [已验收范围](GLZ/CurrentRange.lean)

## 复核

使用项目锁定的 Lean 4.36.0 和 mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。从本目录运行以下命令。初次构建需要计算大量有限证书，请预留运行时间和磁盘空间。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

`Audit.lean` 检查 GLZ 声明，遇到项目公理或定理传递依赖中出现白名单外的公理就会报错。白名单是 Lean 的 `propext`、`Classical.choice`、`Quot.sound`。可单独重放模块，例如运行 `lake env leanchecker GLZ.Extraction`。[审计入口](Audit.lean)

全阶入口的审计通过了 271,982 条 GLZ 定理。`GLZ.conjecture15` 和 `GLZ.pencil_complete_root_counts` 的传递公理依赖均为上述三条标准公理。相应的论文、源码和证书可通过版本 DOI 引用。[v1.2.0 归档](https://doi.org/10.5281/zenodo.24660096)

构建成功后可独立重放新加入的几个数学入口。

```sh
for mod in GLZ.CurrentRange GLZ.NegativeRadii GLZ.SmallParameter GLZ.LargeParameter GLZ.EvenLimit GLZ.QuantitativePeak GLZ.QuantitativeOscillation GLZ.ModularGrid; do
  lake env leanchecker -v "$mod" || exit 1
done
```

正阶数 1 至 16 共 152 列，除原点外合计 2,296 个互异负根，按列分别计数。证书保存有序有理数，Lean 用整数 Horner 运算重算相邻端点的符号，用实数介值定理和次数证明所得根互不相同且覆盖所有复根。构建已收录的证书只需要 Lean。[证书数据](GLZ/Finite.lean) · [验证定理](GLZ/Certificates.lean)

可选的 Python 工具使用 `python-flint` 寻找新端点。例如以下命令为 $k=17,i=9$ 生成单独的 Lean 命题，再交给 Lean 检查。每一列的有效性取决于最后一条命令成功。[端点生成程序](tools/generate_witnesses.py)

```sh
python3 tools/generate_witnesses.py 17 --deleted 9 > /tmp/glz-column.lean
lake env lean /tmp/glz-column.lean
```


## 有限余项的见证重建

24 个文本文件按连续阶数存储取样点与每列的选择位。取样点使用整数尾数和二的幂分母。较大负数改用倒数坐标。每列都检查所选实数的严格次序和相邻求值的严格异号。升序拼接全部数据的 SHA-256 为 `647c3be560de2577d02c08ba969828aedaccb1ddebc439c9bc3ed67ac37a3199`。[见证生成器](tools/generate_finite_probes.py) · [整数核验到根位置的证明](GLZ/FiniteCheck.lean)

安装 `python-flint` 后可在新目录重建见证。以下命令另外使用 GMP 和支持 C++17 的编译器，独立重放全部整数不等式。最后一行报告末阶、接受的列数和变号区间总数。Lean 内核验收范围见上表。

```sh
python3 tools/generate_finite_probes.py /tmp/glz-regenerated
cat data/probes-*.txt > /tmp/glz-all-probes.txt
c++ -std=c++17 -O3 tools/replay_fixed_point.cpp $(pkg-config --cflags --libs gmpxx) -o /tmp/glz-replay
/tmp/glz-replay /tmp/glz-all-probes.txt
```

第 110 阶起，Lean 将节点系数递推与异号区间拆成独立的内核检查。下列命令重建第 110 至 398 阶的入口、验收系数递推，并单独验收第 110 阶的内部列。运行其余阶数时将最后一条命令替换为对应阶数的模块名。正式组装的范围由 `GLZ.checkedThrough` 给出。[生成器](tools/prepare_checked_orders.py) · [系数验收](GLZ/RowEntries.lean) · [区间验收](GLZ/ReadColumns.lean) · [分组算术](GLZ/BatchModular.lean)

```sh
python3 tools/prepare_checked_orders.py 110 398 --split-from 110
lake build GLZ.Checkpoints.Row398:olean
lake build GLZ.Checked.Independent110:olean
```
