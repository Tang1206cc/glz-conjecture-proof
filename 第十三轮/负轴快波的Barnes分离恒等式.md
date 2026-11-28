# 虚轴两支的 Barnes 分离恒等式

设 \(a>1\)、\(v=\sqrt a\)、\(B=1+a\)、\(r>0\)、\(N\ge1\)，取 \(Y=\sqrt{ar}\)、\(A'=\sqrt{B^2+4ar}\)、\(h=h_a(r)\) 与 \(\epsilon=(-1)^N\)。下文的 \(\mathcal C\) 是原物理时间母函数的 \(N![t^N]\) 系数。在 \(c=a/(a-1)^2\) 时，
\[
  P_{N,c}(-r)=-\frac{c^{N/2}(1+r)^{2N+1}}r\,\mathcal C .
\]
沿用原节点拆分与归一。[两列节点留数](../第七轮/33-内部密度小模负轴的真实双波.md) · [真实时间归一](../第八轮/08-正谱参数在负轴上的唯一主波.md)

若 \(h>0\)，令 \(\rho=\sqrt{h^2+\pi^2}\)、\(\alpha=\arctan(\pi/h)\)。定义
\[
 \begin{split}
 R(w)&=\frac{\Gamma(1+w)}{\sqrt{2\pi w}(w/e)^w},\\
 \Xi(w)&=\frac{1-e^{2\pi iBw}}{1-e^{2\pi i a w}},\\
 S(u)&=A'(\cosh u-1)+B(\sinh u-u),\\
 \mathcal J(w)&=\int_{\mathbb R}e^{-wS(u)}\,du\qquad(\Re w>0).
 \end{split}
\]
\(R\) 用主支。以沿射线向外的积分为正向，有精确式
\[
\begin{split}
 \frac{\pi\mathcal C}{\epsilon v^N}
 &=\Im\left[\sqrt a\int_{\arg w=\alpha}
 w^N e^{-(h-i\pi)w}\,\Xi(w)\frac{R(w)}{R(aw)}\mathcal J(w)\,dw\right]\\
 &\quad+\Im\left[a\int_0^{i\infty}w^N(e^{2\pi iw}-1)L_{1/a}(aw)\,dw\right].
 \tag{1}
\end{split}
\]
其中
\[
 B_a(s)=(ar)^s s^{2s}
  \frac{\Gamma(1+as)}{\Gamma(1+s)\Gamma(1+Bs)}
  {}_0F_1(1+Bs;ars^2),\qquad
 L_a(s)=\frac{\pi B_a(s)}{\sin\pi s}.
\]
慢支的乘子在 \(w=it\)、\(t>0\) 时等于实数 \(e^{-2\pi t}-1\)，故慢支余项的绝对值可以只用一个未受扭曲的虚轴慢支包络估计。

## 物理波与虚轴

暂以 \(h\) 作独立变量，固定 \(a\) 和 \(g=2Y/B\)。令
\[
 z_0=\frac{g}{1+\sqrt{1+g^2}},\quad
 t_g(u)=g(z_0-u)+\log(1-z_0^2)-\log(1-u^2),\quad
 \mathcal M_g(z)=\int_{-1}^1\frac{e^{-z t_g(u)}}{\sqrt{1-u^2}}\,du .
\]
指数的 Beta 积分与 Gamma 倍增给
\[
 B_a(s)=e^{hs}\frac{\sqrt a}{\pi\sqrt2}
             \frac{R(as)}{R(s)}\frac{R(Bs)}{R(2Bs)}\mathcal M_g(Bs)
\]
在实际 \(h=h_a(r)\) 时成立。因 \(t_g(u)\ge0\)，\(\mathcal M_g(Bs)\) 在闭右半平面有界于 \(\pi\)。固定 \(a\) 时两组 Gamma 商在这个半平面的原点有有限角内极限，远端由 Stirling 有界。[Beta 插值的推出](../第十二轮/负轴左半时间窗的共用Beta判号.md)

当独立变量 \(h<0\) 时，沿 \(\Re s=1/2\) 向上的积分
\[
 -\frac{1}{2\pi i}\int_{1/2-i\infty}^{1/2+i\infty}s^N L_a(s)\,ds
\]
向右以半整数竖线闭合。外边界由 \(e^{h\Re s}\) 与 \(1/\sin\pi s\) 的独立指数衰减控制，所得留数为 \(\sum_{j\ge1}(-1)^j j^N B_a(j)\)。这条竖线上的积分在 \(|\Im h|<\pi\) 内全纯。固定实际 \(r>0\) 后，也可在其充分小的复邻域中延拓，因为 \(h_a(r)\)、\(g(r)\)、\(z_0(r)\) 解析，且 \(t_g(u)\) 唯一无界的项 \(-\log(1-u^2)\) 与参数脱钩，使得 \(\Im[h_a(r)-B t_g(u)]\) 可以一致保持在 \((-\pi,\pi)\) 的紧子区间。于是两支积分之和作为 \(r>0\) 的实解析函数，与原时间系数在小正 \(r\) 一致，因而在整条正 \(r\) 轴一致。

将线移到虚轴时，水平截线在无穷处指数消失，原点小圆由 \(s^NL_a(s)=O(|s|^{N-1})\) 控制。置 \(I_a=\int_0^{i\infty}s^N L_a(s)\,ds\)。上下两岸用 Schwarz 共轭联系，单支的结果为 \(-\Im I_a/\pi\)。节点给出的两支速度是 \(v\) 和 \(-1/v\)，因此
\[
 \mathcal C=-\frac{v^N}{\pi}\Im(I_a+\epsilon a^{-N}I_{1/a}).
\]
将 \(I_a\) 换为其共轭并对慢支作缩放，可得
\[
 \frac{\pi\mathcal C}{\epsilon v^N}
   =-\Im\int_0^{i\infty}w^N[L_a(-w)+aL_{1/a}(aw)]\,dw .
 \tag{2}
\]
这里 \(s=-w\) 中 \(ds=-dw\)、\(s^N=\epsilon w^N\)，而 \(s=aw\) 中 \(s^Nds=a^{N+1}w^N dw\)。

## Bessel 连接与射线变形

取 \(w\) 在第一象限，\(s=-w\) 用 \(\log s=\log w-i\pi\)。由 Bessel 的定义级数及 Gamma 反射，
\[
 L_a(s)=-(ar)^{(1-a)s/2}s^{(1-a)s}
               \Gamma(-s)\Gamma(1+as)I_{Bs}(2Ys).
\]
设 \(D(w)=(ar)^{(a-1)w/2}w^{(a-1)w}\Gamma(w)\Gamma(1-aw)\)。对第一项换岸所得两个相位是 \(e^{i\pi(1-a) w}\) 与 \(e^{i\pi Bw}\)，故
\[
 L_a(-w)=-e^{2\pi iw}D(w)I_{-Bw}(2Yw),\qquad
 aL_{1/a}(aw)=D(w)I_{Bw}(2Yw).
\]
用 \(I_{-\nu}(z)-I_\nu(z)=(2/\pi)\sin(\pi\nu)K_\nu(z)\) 与
\(\Gamma(1-aw)=\pi aw/[\sin(\pi aw)\Gamma(1+aw)]\)，得到
\[
 L_a(-w)+ae^{2\pi iw}L_{1/a}(aw)
 =-2 aw (ar)^{(a-1)w/2}w^{(a-1)w}
      \frac{\Gamma(w)}{\Gamma(1+aw)}e^{i\pi w}
      \Xi(w)K_{Bw}(2Yw).
 \tag{3}
\]
等式也适用于正虚轴。[Bessel 定义级数](https://dlmf.nist.gov/10.25.E2) · [连接公式](https://dlmf.nist.gov/10.27.E2) · [Gamma 反射](https://dlmf.nist.gov/5.5.E3)

右半平面中，\(2K_{Bw}(2Yw)=\int_\mathbb R e^{-w(2Y\cosh u-Bu)}du\)。沿实轴平移 \(u_0=\operatorname{arsinh}(B/(2Y))\) 后，得 \(2K_{Bw}(2Yw)=e^{-(A'-Bu_0)w}\mathcal J(w)\)。Gamma 比的准确尺度为
\[
 aw (ar)^{(a-1)w/2}w^{(a-1)w}\frac{\Gamma(w)}{\Gamma(1+aw)}
      =\sqrt a\,e^{D_0w}\frac{R(w)}{R(aw)},\quad
 D_0=(a-1)(1+\tfrac12\log r)-\tfrac B2\log a .
\]
快支真实时间公式等价于 \(A'-Bu_0-D_0=h\)。因此 (3) 等于
\[
 -\sqrt a e^{-(h-i\pi)w}\frac{R(w)}{R(aw)}\Xi(w)\mathcal J(w).
 \tag{4}
\]
虚轴上的 \(\mathcal J(w)\) 由 \(K\) 的连续边值定义，(2) 只需其与两支绝对收敛积分相等。[Bessel 实轴积分](https://dlmf.nist.gov/10.32.E9) · [两支实时间恒等式](../第八轮/08-正谱参数在负轴上的唯一主波.md)

只旋转 (4)。固定 \(a,r\) 后，\(S''(u)=2Y\cosh(u+u_0)\ge2Y\)，故 \(S(u)\ge Yu^2\)，有
\[
 |\mathcal J(w)|\le\sqrt{\pi/(Y\Re w)}\qquad(\Re w>0).
\]
在 \(\alpha\le\phi=\arg w\le\pi/2\) 时，\(h\cos\phi+\pi\sin\phi\ge\pi\)。\(R(w)/R(aw)\) 与 \(\Xi(w)\) 在整个扇形有界，后一个商在原点趋于 \(B/a\)。半径 \(T\) 的大弧用 \(e^{-\pi T} T^{N+1/2}\int_\alpha^{\pi/2}(\cos\phi)^{-1/2}d\phi\) 控制。小弧用相同角积分乘 \(O(T^{N+1/2})\) 控制。角积分有限，边界点上的取值可由 \(K\) 连续取得，因而 Cauchy 变形允许保留原虚轴端点。将 (4) 代入 (2) 后得到 (1)。

## 相位与周期商

记 \(m=N+1/2\)。在 (1) 中的主积分归一为
\[
 \sqrt{2\pi/A'}\,\Gamma(m)\rho^{-m}e^{im\alpha}
 \mathbb E\left[\Xi(w)\frac{R(w)}{R(aw)}
                  \sqrt{\frac{A' w}{2\pi}}\mathcal J(w)\right],
 \qquad w=\frac{m}{\rho}Ue^{i\alpha},
\]
其中 \(U\) 服从形状与率都等于 \(m\) 的 Gamma 分布。如果整数相位为 \(m(\pi-\alpha)=j\pi\)，则 \(e^{im\alpha}=i(-1)^{N-j}\)，所以期望的正实投影在 \(\mathcal C\) 中给出 \((-1)^j\)，再由物理归一得到 \(P_{N,c}(-r)\) 的符号 \((-1)^{j+1}\)，条件是慢支被严格压住。

对主射线上的任意正半径，有不依赖该半径的周期商估计
\[
 |\Xi(w)-1|\le
 \frac{2\pi |w|}{e^{2\pi a\Im w}-1}
 \le\frac1{a\sin\alpha}=\frac{\rho}{\pi a}.
\]
第一步来自 \(|1-e^{2\pi i w}|\le2\pi|w|\)，沿从 \(0\) 到 \(w\) 的复线段积分即可得到。这个估计也适用于 \(a\Im w\) 任意靠近 0 的范围。其余判号估计见[主射线与慢支的严格比较](快支Barnes分离与全剩余负轴判号.md)。

## 统一判号至 \(r=a/2\)

**定理。** 若 \(N\ge400\)、\(a>1\)、\(r\le a/2\)、\(h=h_a(r)\ge1\)，则每个整数相位点 \(m\arg(-h+i\pi)=j\pi\) 均满足
\[
                     \operatorname{sgn}P_{N,c}(-r)=(-1)^{j+1}.
\]
此定理同时涵盖原来中等 \(a\) 上要把两支反射积分共同旋转的窗。

先化简参数。\(h_a(r)\) 关于 \(a\) 与 \(r\) 均递增，且 \(h_{3/2}(3/4)<0.853\)，故 \(a>3/2\)。由 \(h\le r+\log r+1\) 和 \(a\mapsto(\log(a/2)+1)/a\) 的最大值 \(1/2\)，有 \(h/a\le1\)。所以 \(\rho/a<2.33\)。整数相位给 \(\alpha\ge\pi/(2m)\)，故由 \(\rho=\pi/\sin\alpha\) 和 \(\sin x\ge x-x^3/6\) 有 \(\rho<2.01m\)。同时 \(\cos\alpha\ge(1+\pi^2)^{-1/2}>0.30\)。[真实时间的导数与上界](../第十二轮/负轴左半时间窗的共用Beta判号.md)

取 \(w=(m/\rho)Ue^{i\alpha}\)，记 \(\gamma=A'|w|\)、\(D_J(w)=\sqrt{A'w/(2\pi)}\mathcal J(w)\)、\(c_0=0.30\)。因为 \(A'\ge a\)，有 \(\gamma\ge m U/2.33\)。令
\[
 F(u)=S(u)/A'=\cosh u-1+b(\sinh u-u),\qquad b=B/A'\in(0,1).
\]
对所有实 \(u\)，\(F(u)\ge e^{-|u|}-1+|u|\)。这来自把 \(F\) 写成 \(e^u-1-u\) 与 \(e^{-u}-1+u\) 的凸组合。于 \(|u|\le1/2\)，有
\[
 F(u)\ge(5/12)u^2,\qquad
 0\le E(u)=\cosh u-1-u^2/2\le0.048u^4,\qquad
 |O(u)|=|b(\sinh u-u)|\le0.19|u|^3 .
\]
第一界由 \(e^{-|u|}\) 的三阶截断得到，后二界由各自首个非零余项及 \(\cosh(1/2)\) 得到。

对 \(u,-u\) 的被积函数取平均。令 \(z=A'w\)，则在 \(|u|\le1/2\)，
\[
 \left|\frac{e^{-zF(u)}+e^{-zF(-u)}}2-e^{-zu^2/2}\right|
 \le0.048\gamma |u|^4 e^{-c_0\gamma u^2/2}
   +\frac{0.19^2}{2}\gamma^2 |u|^6e^{-(5/12)c_0\gamma u^2}.
\]
第一项沿 \(u^2/2\) 与 \(u^2/2+E\) 之间积分。第二项把 \(e^{-z(u^2/2+E\pm O)}\) 在 \(\pm O=0\) 展开到一次，配对后一阶完全抵消，且二阶余项的指数是 \(F(\pm u)\) 与 \(u^2/2+E\) 的实凸组合。故可用两者共有的 \((5/12)u^2\) 下界。对 \(|u|\ge1/2\) 用 \(F(u)\ge0.1+0.39(|u|-1/2)\) 及 \(u^2\ge1/4+(|u|-1/2)\)。后一个是二次函数在 \(1/2\) 的切线，前一个是最小作用量 \(e^{-|u|}-1+|u|\) 在同一点的切线。将中段正的 Gaussian 矩扩大到实线，并归一到复 Gaussian 的模长 \(\sqrt{2\pi/\gamma}\)，得到
\[
 |D_J(w)-1|\le
 \frac{2.922+34.657}{\gamma}
 +\frac{4e^{-c_0\gamma/8}}{c_0\sqrt{2\pi\gamma}}
 +\frac{2e^{-0.1c_0\gamma}}{0.39c_0\sqrt{2\pi\gamma}}.
 \tag{5}
\]
在 \(U\ge3/4\) 时 \(\gamma\ge (3/4)400.5/2.33\)，右侧小于 \(0.31\)。对所有 \(U>0\)，在 \(|u|\le1\) 用 \(F(u)\ge u^2/3\)，在 \(|u|\ge1\) 用 \(F(u)\ge e^{-1}|u|\)，给 \(|D_J|\le3+8/\sqrt\gamma\le3+U^{-1/2}\)。后一段线性界由凸函数 \(e^{-x}-1+x\) 除以 \(x\) 后递增得到。

同一 \(U\ge3/4\) 的区域中，
\[
 2\pi a\Im w=\frac{2\pi^2 a mU}{\rho^2}
    >\frac{2\pi^2(3/4)}{2.33\cdot2.01},
 \qquad |\Xi(w)-1|\le\frac{2}{e^{2\pi a\Im w}-1}<0.09.
\]
对所有 \(U>0\)，上一节给 \(|\Xi|\le1+\rho/(\pi a)<1.75\)。

令 \(\mathcal R(w)=R(w)/R(aw)\)，\(\mathcal R_0=\mathcal R((m/\rho)e^{i\alpha})\)。Binet 的 Laplace 表示分部积分给 \(|z(\log R)'(z)|\le1/2\) 于闭右半面，也给 \(R\) 在实正轴递减。由另一 Binet 表示
\[
 \log R(z)=2\int_0^\infty\frac{\arctan(t/z)}{e^{2\pi t}-1}\,dt
\]
可知 \(\Im\log R(z)\le0\) 于上半右象限，因为 \(t/z\) 的实部为正而虚部非正，该反正切的虚部也非正。从正实轴旋转的导数界进一步给 \(\Im\log R(z)\ge-\arg(z)/2\)。所以 \(\Re\mathcal R(w)\ge\cos(\alpha/2)|\mathcal R(w)|>0.80|\mathcal R(w)|\)。实轴比值大于等于 1，再由旋转的导数界得 \(|\mathcal R_0|\ge e^{-\alpha}>0.28\)。同一导数界沿射线积分得到
\[
 \min(U,U^{-1})\le |\mathcal R(w)/\mathcal R_0|\le \max(U,U^{-1}).
\]
[Binet 的反正切式](https://dlmf.nist.gov/5.9.E10) · [Binet 的 Laplace 式](https://dlmf.nist.gov/5.9.E10_2) · [导数界的分部积分](../第十二轮/负轴左半时间窗的共用Beta判号.md)

在 \(U\ge3/4\) 时，\(|\Xi D_J-1|<0.09+0.31+0.09\cdot0.31<0.428\)，故 \(\Re(\Xi\mathcal R D_J)>0.37|\mathcal R|\)。\(U\in[3/4,2]\) 时 \(|\mathcal R|\ge|\mathcal R_0|/2\)，且此区间的 Gamma 质量由方差界给为至少 \(1-16/m>0.96\)。对 \(U<3/4\)，上述全局界给 \(|\Xi\mathcal R D_J|\le7|\mathcal R_0| U^{-2}\)。降形状至 \(m-2\)，用 \(1_{U<3/4}\le e^{m/4-mU/3}\) 得
\[
 7\mathbb E[U^{-2};U<3/4]
 \le7\frac{m^2\Gamma(m-2)}{\Gamma(m)}e^{m/4}(4/3)^{-m+2}
 <10^{-5}.
\]
右侧在 \(m\ge400.5\) 递减。主期望实部因而大于 \(0.17|\mathcal R_0|>0.04\)。[常数的严格有理外包复算](verify_barnes_half_radius.py)

最后估计 (1) 的慢支。\(g=2\sqrt{ar}/B\le\sqrt2\)。代 \(u=\sin\beta\) 后，\(p(\beta)=t_g(\sin\beta)\) 的二阶导数 \(2\sec^2\beta+g\sin\beta\) 大于 \(0.58\)，且 \(p\) 在 \(\beta_0=\arcsin z_0\) 唯一驻定。对虚轴 \(iy\) 的积分，把距 \(\beta_0\) 至多 \(y^{-1/2}\) 的近段用长度控制，两个余段各分部积分一次。因 \(p'\) 单调，且每段最近端的 \(|p'|\ge0.58 y^{-1/2}\)，每段模长至多 \(2/(0.58\sqrt y)\)。所以 \(|\mathcal M_g(iy)|<9/\sqrt y\)。以 \(A_g\sqrt\pi(iy)^{-1/2}\) 归一后模长小于 7，其中 \(A_g=(1+g^2)^{-1/4}=\sqrt{B/A'}\)。

虚轴的两个 Gamma 比可精确控制。由 Gamma 反射与共轭，
\[
 |R(it)|^2=\frac1{1-e^{-2\pi t}},\qquad
 |R(it)/R(ait)|\le1+t^{-1/2},\qquad
 |R(iBt)/R(2iBt)|\le\sqrt2.
\]
同时 \(1/(1-e^{-2\pi at})\le1+t^{-1}\)，慢支的外乘子不超过 1。把慢支中的 \(aL_{1/a}(ait)\) 写成虚轴 Beta 积分后，提出 \(\sqrt a\sqrt{2\pi/A'}\,t^{-1/2}e^{-\pi a t}\)。其余模长由上述 Gamma 比、归一 Beta 变换及几何商控制。用 \((1+t^{-1/2})(1+t^{-1})\le4(1+t^{-2})\)，总包络可取 \(50(1+t^{-2})\)。与主支正尺度 \(\sqrt a\sqrt{2\pi/A'}\,\Gamma(m)\rho^{-m}\) 比较，慢支相对模长至多
\[
 50\left(\frac\rho{\pi a}\right)^m
        \left(1+\frac{(\pi a)^2}{(m-1)(m-2)}\right)
 \le 50(0.75^m+5\cdot0.75^{m-2})<0.001 .
\]
这里 \(\rho/(\pi a)<0.75\) 与 \(\rho^2/[(m-1)(m-2)]<5\) 分别由 \(\rho/a<2.33\) 与 \(\rho<2.01m\) 得到。这不足以改变主期望的严格投影，故由 (1) 的相位及物理归一得到结论。
