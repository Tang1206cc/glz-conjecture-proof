# 正轴的 Bessel–Gamma 精确式与有效 Airy 判号

设 \(N=2d+e\ge2\)，\(e\in\{0,1\}\)，\(m=N+1\)，\(P_{N,c}(x)=Q_N(x,c(1-x))\)。沿用[正轴双 Gamma 反射积分](../第九轮/正轴振荡区与外端连接.md)，记
\[
 x_*=1+1/(4c),\quad \nu=\sqrt{x_*/x},\quad
 \sigma=(1+4c)^{-1/2},\quad b=\sqrt{c/x},\quad
 a=d\,\nu(1+\sigma),\quad g=d\,\nu(1-\sigma).
\]
其中 \(x>x_*\)、\(c>0\)，故 \(0<\nu,\sigma<1\)。另置
\[
 W=\nu\{W_*+2\sigma\log(1/\nu)\},\quad
 W_*=\int_0^\sigma-\log(1-t^2)\,dt,\quad
 \Delta=2\pi\nu(1+\sigma),\quad
 \mathfrak s(z)=\frac{\Gamma(1+z)}{\sqrt{2\pi z}(z/\exp(1))^z}.
\]

## 精确的一维判号积分

令 \(w(t)=\mathfrak s(at)/\mathfrak s(gt)>0\)。则 \(P_{N,c}(x)\) 的符号等于
\[
 \int_0^\infty t^{m-1}e^{-dWt}w(t)
 \left\{
 J_{2d\nu t}(2dt)
 -
 \Re\!\left[e^{id\Delta t} H_{2d\nu t}^{(1)}(2dt)\right]
 \right\}\,dt                                                     \tag{1}
\]
的符号。这里 \(J\) 与 \(H^{(1)}\) 分别为第一类 Bessel 和第一类 Hankel 函数。

证明时置 \(z=u+i\pi/2\)，则旧复参数 \(C=i[W+2\nu z-2\sinh z]\)。将 \(z\) 围道取为负实轴至 0，再沿虚轴至 \(i\pi/2\)，最后沿 \(z=v+i\pi/2\) 至右无穷。在左、竖直、右三段，\(\Im C\) 分别为 \(W+2(\sinh |v|-\nu|v|),W,W+2\nu v\)，皆严格正。与旧常虚部轮廓之间的竖直连接利用 \(\Im C\) 关于 \(\Im z\in[0,\pi/2]\) 的同向性，仍在 \(\Im C>0\) 内。远端连接弧上 \(|C|\) 按 \(e^{|v|}\) 增长，先积分 \(q\) 的表示使连接弧贡献消失。用原解析延拓把 \(q\) 旋至 \(-it\)，两支共同的 Gamma 振幅正是 \(w(t)\)，第二支多因子 \(e^{id\Delta t}\)。换序合法，因 \(w(t)\le1\) 且在三段上对 \(z\) 的绝对积分界除 \(e^{-dWt}\) 后至多为
\[
 \frac{\Gamma(1/3)}{3}\left(\frac3{dt}\right)^{1/3}+\frac\pi2+\frac1{2d\nu t}.
 \tag{2}
\]
乘 \(t^{m-1}\) 后可积。将右端方向继续至 \(\Im z=\pi\)，用 Schläfli–Sommerfeld 积分，得到 \(\int e^{2dt(\sinh z-\nu z)}dz=\pi i H_{2d\nu t}^{(1)}(2dt)\)。延长的竖直弧上 \(\Re\sinh z\le0\) 且 \(e^{-2d\nu t\Re z}\) 衰减。旋转给因子 \(i^{-m}\)，再乘奇偶投影因子 \(i^e\)，有 \(i^{e-m}=(-1)^d(-i)\)。与反演前因子的 \((-1)^d\) 合并，得到 (1) 的号。[NIST DLMF，Schläfli–Sommerfeld 围道](https://dlmf.nist.gov/10.9.E18)

式 (2) 乘 \(2/\pi\) 是 (1) 大括号的显式绝对界。因此对任一给定有限 \(N,c,x\)，截断 (1) 的两个尾部可由不完全 Gamma 积分直接控制，而中间只需一维有界区间上的验证积分。

## 一致的 Gamma 振幅控制

Binet 公式给 \(\log\mathfrak s(z)=\int_0^\infty e^{-zy}K(y)\,dy/y\)，其中 \(K(y)=1/(e^y-1)-1/y+1/2\)。有 \(0\le K<1/2\)，并且 \(K'(y)=1/y^2-[2\sinh(y/2)]^{-2}>0\)。因而对实 \(z>0\)，\(-z(\log\mathfrak s)'(z)=\int_0^\infty e^{-u}K(u/z)du\) 属于 \((0,1/2)\) 且随 \(z\) 递减。因此
\[
 0\le t(\log w)'(t)\le1/2,\qquad
 \min(1,\sqrt U)\le\frac{w(t_0U)}{w(t_0)}
                              \le\max(1,\sqrt U) .                \tag{3}
\]
这里 \(t_0>0\)、\(U>0\) 任意。另一方面，在 \(|\arg z|\le\pi/4\) 由积分取模得到 \(|z(\log\mathfrak s)'(z)|\le1/\sqrt2\)。沿两个参数的同角圆弧分别积分，给
\[
  \left|\frac{\mathfrak s(a t e^{i\pi/4})}{\mathfrak s(g t e^{i\pi/4})}\right|
                      \le 4\,w(t)\qquad(t>0).                     \tag{4}
\]
这里的常数独立于 \(g\downarrow0\)。[NIST DLMF，Binet 的积分公式](https://dlmf.nist.gov/5.9.E10_2)

## 显式 Airy 核误差

取 \(\beta=\arccos\nu\) 并假定 \(\nu\ge1/2\)，即 \(0\le\beta\le\pi/3\)。对 \(t>0\) 置 \(\gamma=(dt)^{-1/3}\)、\(B=\beta/\gamma\)、\(\mu_t=2(1-\nu)/\gamma^2\)。令
\[
 M_k=\frac{6^{(k+1)/3}}3\Gamma((k+1)/3),\qquad
 K_A(B)=\frac1\pi\left[
 \frac{B^6}{72}+
 \frac{\sqrt2}{12}\sum_{k=0}^5\binom5k B^{5-k}2^{k/2}M_k+
 \frac{18\sqrt2}{\pi^2}+1\right].
\]
则对每个 \(t>0\) 有
\[
 \left|\gamma^{-1}J_{2d\nu t}(2dt)-\operatorname{Ai}(-\mu_t)\right|
                     \le \gamma^2 K_A(B).                        \tag{5}
\]
可将各 \(M_k\) 换成
\(\int_0^\infty s^k e^{-s^3/6-3Bs^2/4}ds\) 得到实际较紧的逐点界。

取 Schläfli 上围道为负实轴至 0，竖直至 \(i\beta\)，然后沿 \(z=v+i(\beta+v)\) 走至 \(\Im z=\pi/2\)，再水平延伸。比较 Airy 上围道时，可用同一缩放围道的斜线继续到无穷。负实轴对两积分都只贡献实部。竖直段上，两指数都是纯虚数。在斜线段，由 \(\sinh v\cos v\le v-v^3/6\) 和 \(\sinh v\sin v\ge2v^2/\pi\)，有
\[
 \Re\,2(\sinh z-\nu z)\le-\nu v^3/3-(4/\pi)\sin\beta\,v^2 .
\]
前一初等不等式可在 \(0\le v\le\pi/2\) 上把 \(\sinh v/v\le1+v^2/5\) 与 \(\cos v\le1-v^2/2+v^4/24\) 相乘得到。\(\sinh\) 界由首项后的级数比不超过 \((\pi/2)^2/20\) 得到。另一方面，Airy 指数在 \(\zeta=z/\gamma=iB+(1+i)s\) 上的实部是 \((\mu_t-B^2)s-2Bs^2-2s^3/3\)。由 \(B^2\ge\mu_t\)、\(\sin\beta/\gamma\ge 2B/\pi\)，两个指数的实部都不超过 \(-s^3/6-3Bs^2/4\)。这避免了把正的线性项绝对化所致的大指数常数。

有限斜线段上 \(|z|\le\pi/\sqrt2\)，故 \(|2\sinh z-2z-z^3/3|\le |z|^5\cosh|z|/60\le |z|^5/12\)。用两个指数之差的积分形式，竖直段的归一误差至多 \(\gamma^2 B^6/72\)，斜线段至多
\[
 \frac{\sqrt2\,\gamma^2}{12}
  \int_0^\infty(B+\sqrt2s)^5 e^{-s^3/6-3Bs^2/4}\,ds .
\]
原水平尾部的归一界至多 \(\gamma^2/(2\nu)\)。Airy 延长斜线尾部令 \(L=(\pi/2-\beta)/\gamma\)，由 \(\sqrt2\int_L^\infty e^{-2s^3/3}ds\le\sqrt2/(2L^2)\) 得界 \(18\sqrt2\gamma^2/\pi^2\)。取两积分虚部除以 \(\pi\)，即得到 (5)。[NIST DLMF，Airy 围道积分](https://dlmf.nist.gov/9.5.E4)

## 可计算的 Airy 检验点条件

设 \(t_0=m/(dW),\ \gamma_0=(W/m)^{1/3},\ B_0=\beta/\gamma_0,\ \mu=2(1-\nu)/\gamma_0^2\)。以下期望中的 \(U\) 服从形状 \(m\)、率 \(m\) 的 Gamma 分布。记
\[
 G_m(p)=\mathbb E U^p=\frac{\Gamma(m+p)}{m^p\Gamma(m)},\qquad
 \mathbb E[U^p(U-1)^2]=G_m(p)\frac{m+p(p+1)}{m^2}.
\]
令 \(D(U)=U^{-1/3}+U^{1/6}\)、\(A_0(m)=\mathbb E[\min(U^{-1/3},U^{1/6})]\)、\(u(x)=\operatorname{Ai}(-x)\)。定义
\[
\begin{split}
 E_A&=\gamma_0^2\,\mathbb E[D(U)U^{-2/3}K_A(B_0 U^{1/3})],\\
 E_M&=|\mu u'(\mu)|\,\mathbb E\!\left[
        \left(\frac29+\frac{D(U)}9\right)(1+U^{-4/3})(U-1)^2\right]\\
 &\quad+\frac{\mu^3}2\mathbb E[D(U)(1+U^{2/3})(U-1)^2],\\
 K&=(W+\pi\nu)/\sqrt2,\qquad
 E_R=\frac{4}{\pi\gamma_0}\left(\frac WK\right)^m
 \sum_{p=0,\,1/3,\,1}D_p(K/m)^p
     \left[G_m(-p)+\sqrt{W/K}\,G_m(1/2-p)\right],\\
 &(D_0,D_{1/3},D_1)=(4,2,1/\nu).
\end{split}                                                        \tag{6}
\]
全部量由 Gamma 矩、不完全 Gamma 积分及一处 Airy 函数值计算。只要
\[
                |u(\mu)|\,A_0(m)> E_A+E_M+E_R,                    \tag{7}
\]
就有 \(\operatorname{sgn}P_{N,c}(x)=\operatorname{sgn}u(\mu)\)。

为证 (7)，在 (1) 的主 \(J\) 部分令 \(t=t_0U\)，除以共同正常数后用 (5)。权
\(p(U)=U^{-1/3}w(t_0U)/w(t_0)\) 介于 \(\min(U^{-1/3},U^{1/6})\) 与 \(D(U)\) 之间，且 \(|U p'(U)|\le p(U)/3\)，均由 (3) 得到。核误差至多 \(E_A\)。对 \(\mathbb E[p(U)u(\mu U^{2/3})]\)，围绕 \(\mu\) 作实 Taylor 展开。可用全轴 \(|u(x)|\le1\) 及 \(u''(x)=-x u(x)\)。前一界例如在 \([0,1]\) 上令 \(E=u^2+u'^2\)，有 \(E'\le(1-x)E\) 且 \(E(0)e^{1/2}<1\)，在 \(x\ge1\) 用 \(u^2+u'^2/x\) 单调下降。初值界由标准 Airy 初值和 \(\Gamma(1/3)\ge9/4,\ \Gamma(2/3)\ge9/10\) 得出，两个 Gamma 下界可在 \([0,1]\) 用 \(e^{-t}\ge1-t\) 积分。一次项利用 \(\mathbb E(U-1)=0\)，并用
\[
 |p(U)-1|\le\tfrac13(1+U^{-4/3})|U-1|,\quad
 |U^{2/3}-1-\tfrac23(U-1)|\le\tfrac19(1+U^{-4/3})(U-1)^2 .
\]
二次项用 \(|U^{2/3}-1|\le|U-1|\)。这些界给 \(E_M\)，并把主项化成 \(u(\mu)\mathbb E p(U)\)。[NIST DLMF，Airy 初值](https://dlmf.nist.gov/9.2)

第二项 \(E_R\) 来自反射支，它可以单独沿 \(q=t e^{-i\pi/4}\) 积分。在第 3 节倾斜围道上，\(\Re(C+\Delta)\ge\pi\nu\) 且 \(\Im C\ge W\)。左段的 \(\Im C-W\ge |v|^3/3\)，中间段长度小于 4，右水平尾为 \(\Im C-W=2\nu v\)。因此对 \(z\) 的绝对积分界为 \(e^{-d Kt}[4+2(dt)^{-1/3}+(d\nu t)^{-1}]\)。用 (4)、(3) 的 \(\max(1,\sqrt{t/t_0})\le1+\sqrt{t/t_0}\)，再换元 \(U_K=dKt/m\) 即得 \(E_R\)。这里的 \(\pi\gamma_0\) 在分母来自左边 \(J\) 的 Airy 归一。故 (7) 充分。

最后，\(\mu\) 在全部 \(0<\nu<1\) 上严格随 \(T=1-\nu\) 增加。事实上 \(T W_T'/W=2\sigma T/W-T/\nu\le1\)，因为 \(W\ge2\sigma\nu\log(1/\nu)\ge2\sigma\nu T\)。故 \(d\log\mu/dT\ge1/(3T)\)。所选 Airy 检验点由 \(\mu\) 唯一排序。给定固定的有限个非零 \(u(\mu)\)，(6)–(7) 对 \(N\) 的门槛具有可计算的一致上界。使用 \(W<2,\ B_0\le(\pi/3)\sqrt\mu\)，可见 \(E_A=O_\mu(m^{-2/3})\)、\(E_M=O_\mu(m^{-1})\)。在 \(\nu\ge1/2\) 上 \(W/K\) 一致小于 1，且 \(E_R\) 中负的 \(W^{1/3}\) 次幂被 \((W/K)^m\) 吸收。因此本节可代替 Airy 小 \(o\) 的定性步骤。Gaussian 整数相位的有效阈值和它与这些有限 Airy 检验点的重叠仍须量化。

## 四个转折根的统一整数门槛

令 \(\mu_j=-a'_{j+1}\)，其中 \(a'_l\) 是 \(\operatorname{Ai}'\) 的第 \(l\) 个负零点，按模长增加编号。以下用更紧的显式误差，在 \(N\ge364\) 和所有 \(c>0\) 上统一验证了 \(j=1,2,3,4\) 检验点的符号 \((-1)^j\)。与 \(x_*\) 处的严格正符号合并，在转折点与第 4 个检验点间得到至少四个不同实根。[NIST DLMF，Airy 零点及编号](https://dlmf.nist.gov/9.9)

给定下界 \(m\ge M=365\)，固定 \(\mu=\mu_j\)。因 \(W_*\le 2-2\log 2<0.614\)、\(\nu\log(1/\nu)\le1-\nu\)，有 \(W\le0.614+\mu (W/m)^{2/3}\)。在 \(0.614+\mu M^{-2/3}<1\) 时，这先推出 \(W<1\)，再推出
\[
 \overline W=0.614+\mu M^{-2/3}\ge W,\qquad
 \overline\gamma=(\overline W/M)^{1/3},\qquad
 \underline\nu=1-\mu\overline\gamma^2/2\le\nu.
\]
令 \(\overline\beta=\arccos\underline\nu\)、\(H=\pi/2-\overline\beta\)、\(\overline B=\sqrt\mu/(1-\overline\beta^2/24)\)。则 \(\sqrt\mu\le B_0\le\overline B\)，因为 \(\sin(\beta/2)\ge(\beta/2)(1-\beta^2/24)\)。对整数 \(m\ge M\)，可在全部 Gamma 幂矩中使用
\[
  \overline G(p)=
  \begin{cases}1,&0\le p\le1,\\G_M(p),&p<0\text{ 或 }p>1.\end{cases}
\]
后者来自正整数形状的 Gamma 均值随阶数增加在凸序下减小，证明是对 \(m+1\) 个留一均值使用 Jensen 不等式。

Airy 混合误差在导数零点只保留二次项。实际上 \(\sup_{x\ge0}|u(x)|<3/5\)，因为第 4 节的能量论证可用精确初值验证 \(E(0)e^{1/2}<9/25\)。结合
\[
 |U^{2/3}-1|\le\tfrac23 |U-1|\max(1,U^{-1/3}),\qquad
 P(U)\le\max(U^{-1/3},U^{1/6})
\]
（这里 \(P(U)=U^{-1/3}w(t_0U)/w(t_0)\)），Taylor 误差至多
\(\tfrac{2\mu^3}{15}\mathbb E[\max(U^{-1},U^{5/6})(U-1)^2]\)。用 \(\max(U^{-1},U^{5/6})\le1+(1+U^{-1})|U-1|\) 及 Cauchy–Schwarz，该误差可统一用
\[
 \frac{2\mu^3}{15}\left\{\frac1M+
   \frac{\sqrt{3+6/M+6\overline G(-1)+(3+2/M)\overline G(-2)}}{M^{3/2}}\right\}
 \tag{8}
\]
控制。这里 \(\mathbb E[(U-1)^2]=1/m\)，而 \(\mathbb E[U^p(U-1)^4]=G_m(p)m^{-4}\) 乘 \(3m^2+6m,\ 3m^2-2m,\ 3m^2+2m\) 分别适用于 \(p=0,-1,-2\)。主振幅下界可简化为
\[
 A_0(m)\ge
 1-\frac{\sqrt{1+2\overline G(-4/3)+\overline G(-8/3)}}{3\sqrt M}.
 \tag{9}
\]
这由 \(\min(U^{-1/3},U^{1/6})\ge1-(1+U^{-4/3})|U-1|/3\) 得到。

对核误差保留圆锥的 Gaussian 衰减，并在两个位置保留更紧的 \(\cosh |z|\) 系数。竖直段只用 \(\cosh|z|\le\cosh\overline\beta\)，所以其未除 \(\pi\) 的点误差是
\(\gamma^2\cosh(\overline\beta)B^6/360\)。右段在 \(U\ge1/2\) 上用
\[
 \cosh|z|\le\cosh(\overline\beta)\exp(\sqrt2\,\gamma s),\qquad
 \sqrt2\,\gamma s\le \eta B s^2+\frac{\gamma^2}{2\eta B},\quad \eta=1/8.
\]
同时实际衰减至少 \(4(\sin\beta/\beta)Bs^2/\pi\)。因此右段的误差由第 3 节的五次余项给出，上界取
\[
 \frac{\sqrt2\gamma^2}{60}\cosh(\overline\beta)
   \exp(\overline\gamma^2/(\eta\sqrt\mu))
   \sum_{k=0}^5\binom5k B^{5-k}2^{k/2}
       \frac{\Gamma((k+1)/2)}{2(\lambda B)^{(k+1)/2}},
 \quad
 \lambda=\frac4\pi(1-\overline\beta^2/6)-\eta .
 \tag{10}
\]
这里 \(\gamma^2/B\le2\overline\gamma^2/\sqrt\mu\) 对 \(U\ge1/2\) 成立。对 \(U<1/2\)，保留第 3 节的 \(5\) 倍 \(\cosh\) 与 \(3B/4\) Gaussian 衰减，此时可用
\[
 \mathbb E[U^p;U<1/2]\le
 2^{-p}\overline G(p)(e^{1/2}/2)^M
\]
替代其幂矩，直接来自在该事件用 \(e^{-mU}\ge e^{-m/2}\)。以上各项以 \(D(U)\) 主控 \(P(U)\)，代入 \(B=B_0U^{1/3}\)、\(\gamma=\gamma_0 U^{-1/3}\)，并在分子的非负幂 \(B_0^{5-k}\) 上用 \(\overline B\)，分母的 \(B_0^{(k+1)/2}\) 上用 \(\sqrt\mu\)。对 Airy 右尾可改用
\[
 \sqrt2(\gamma/H)^4\int_0^\infty s^4e^{-2s^3/3}ds
       =\frac{\sqrt2}{3}(3/2)^{5/3}\Gamma(5/3)(\gamma/H)^4 .
\]
原水平尾用 \(\gamma^5/(4\underline\nu^2H)\)，因为 \(e^{-z}\le1/z\)。例如核误差的平均由上述点误差乘 \(D(U)\) 后取 Gamma 期望并除 \(\pi\)，脚本逐项计算。

反射误差 (6) 直接在 \(K_{\min}=\pi\underline\nu/\sqrt2\)、\(K_{\max}=(\overline W+\pi)/\sqrt2\)、\(\rho=\sqrt2\,\overline W/(\overline W+\pi\underline\nu)\) 上作单调主控。前因子 \((W/K)^m/\gamma_0\) 可用 \((M/K_{\min})^{1/3}\rho^{M-1/3}\)，因为 \(\log\rho+1/(3M)<0\)。

最后使用 Arb 有向舍入代入 (8)–(10) 和上述核尾及反射误差。四个主幅下界依次大于 \(0.404,0.367,0.345,0.330\)，相应的总误差依次小于 \(0.032,0.078,0.147,0.238\)。第 \(j+1\) 个 Airy 导数零点处的符号是 \((-1)^j\)，均有严格余量。\(P_{N,c}(x_*)>0\) 则由路径支撑和 \(P_{N,c}(1)>0\) 得到。因 \(\mu\) 严格递增，端点与四个检验点构成四个互不重叠的变号区间。这消除了原正轴转折步骤中的定性小 \(o\)。[路径猜想的正轴支撑](../第七轮/56-正参数对角的负根支撑.md) · [Arb 复算脚本](verify_effective_airy_turn.py)

## 转折检验点的有限阶相位编号

令 \(R_*=2(\sin\beta-\nu\beta)=2\int_0^\beta t\sin t\,dt\)，\(C_*=R_*+iW\)，\(\Psi=(N+\tfrac12)\arg C_*\)。对任一上述 \(\mu\) 检验点，
\[
 d\pi+\frac{\pi}{4}-(\Psi-e\pi/2)=(m-\tfrac12)\arctan(R_*/W).
\]
把 \(t-t^3/6\le\sin t\le t\) 代入 \(R_*\) 的积分，并用 \(\sqrt\mu\le\beta/\gamma_0\le\overline B\)，得
\[
 \frac{2\mu^{3/2}}{3m}(1-\overline\beta^2/10)
 \le R_*/W\le
 \frac{2\mu^{3/2}}{3m}(1-\overline\beta^2/24)^{-3}.
\]
再用 \(x-x^3/3\le\arctan x\le x\)。相同 Arb 脚本验证，第 \(j\) 个检验点的相位 \(\Psi-e\pi/2\) 与 \((d-j)\pi\) 相差严格小于 \(\pi/2\)，对全部 \(c>0,\ N\ge364\) 成立。具体地，第 4 个检验点的相位距终点落在 \((13.1584,13.5489)\) 内，其符号为正。因此原 Gaussian 判号只需覆盖到 \(\Psi-e\pi/2=(d-5)\pi\)，第 4 个检验点与该整数点之间会给第五个不同根。整数点的有效判号已在独立笔记中给出。[精确鞍点反演与正轴拼接](正轴鞍点精确反演与有效拼接.md)
