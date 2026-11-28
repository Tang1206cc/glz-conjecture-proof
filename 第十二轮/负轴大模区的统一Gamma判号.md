# 负轴大模区的统一 Gamma 判号

令 \(N=2d+e\ge2\)、\(e\in\{0,1\}\)、\(v=\sqrt{1+(4c)^{-1}}+(2\sqrt c)^{-1}\)、\(a=v^2\)。使用已有负轴快支相位
\[
 T(r)=\frac{-h_v(r)+\mathrm i\pi}{v},\qquad \Phi_N(r)=(N+\tfrac12)\arg T(r).
\]
**定理。** 对每个 \(c>0\) 和 \(N\ge2\)，若 \(r\ge5a\) 且 \(\Phi_N(r)=j\pi\)，则 \(\operatorname{sgn}P_{N,c}(-r)=(-1)^{j+1}\)。其中同一个检验点也可写为
\[
 h_v(r)=\frac{\pi}{\tan(\pi(N-j+1/2)/(N+1/2))}.
\]
因此，大模区内的相邻整数相位点都严格异号。该定理覆盖奇、偶两阶及所有正谱参数，并且与内区使用同一编号。[负轴的相位公式](../第八轮/08-正谱参数在负轴上的唯一主波.md)

## 两支共用一个实作用量

写 \(\eta=1/a\in(0,1)\)、\(\kappa=\sqrt{a/r}\le1/\sqrt5\)、\(y_0=\kappa(1+\eta)/2\)、\(u_0=\operatorname{arsinh}y_0\)，并令
\[
\begin{aligned}
 L&=\kappa\big[(1-\eta)(1-\log\kappa)+\eta\log\eta\big],\\
 R_0&=2\cosh u_0-2y_0u_0,\qquad
 Z=R_0-L-\mathrm i\pi\kappa\eta,\qquad
 \Delta=2L-\mathrm i\pi\kappa(1-\eta),\\
 s(u)&=2\cosh u_0(\cosh u-1)+2\sinh u_0(\sinh u-u),\\
 \mathfrak s(z)&=\frac{\Gamma(1+z)}{\sqrt{2\pi z}(z/\exp(1))^z},
 \qquad w(q)=\frac{\mathfrak s(d\eta\kappa q)}{\mathfrak s(d\kappa q)} .
\end{aligned}
\]
原双 Gamma 反射积分中，将次支的实变量反射，再将两条实轮廓移至共同驻点。于是两个积分的指数分母分别为 \(Z+s(u)\) 与 \(Z+\Delta+s(u)\)，前因子分别为 \(w(q)\) 与 \(w(q)^{-1}\)。其奇偶组合及原多项式的符号为
\[
 \mathcal I=\int_{\mathbb R}\int_0^\infty q^N
       \exp[-dq(Z+s(u))]
       \big[w(q)+(-1)^e e^{-d\Delta q}w(q)^{-1}\big]\,dq\,du,
 \qquad
 \operatorname{sgn}P_{N,c}(-r)=(-1)^{N+1}\operatorname{sgn}\Im\mathcal I .
 \tag{1}
\]
驻值的显式恒等式是 \(Z=\eta\kappa(h_v(r)-\mathrm i\pi)\)。这些式子在充分小的 \(\kappa\) 下直接由原双 Gamma 期望、反射公式及变量替换得到。具体地，取 \(A=v/\sqrt c,\ B=1/(v\sqrt c),\ b_0=\sqrt{c/r}\)，置 \(X=dq e^u,\ Y=dq e^{-u}\)。从两支 Gamma 比值提出 \(1/(\sqrt{AB}\,d b_0 q)\)，再合并 \((db_0q)^e\)、原 Gamma 密度及 Jacobian，得到省略的共同正因子 \(2d^{2d+2}(db_0)^{e-1}/[\pi\Gamma(d+1)^2\sqrt{AB}]\)。[双 Gamma 期望与反射式](../第九轮/负轴大模长端的Gamma极限.md) · [奇偶前因子](../第十轮/大谱参数负轴远端的奇偶Gamma拼接.md) · [Gamma 反射公式](https://dlmf.nist.gov/5.5.E3)

(1) 对 \(0<\kappa\le1/\sqrt5\) 仍成立。确切地，
\[
 0<\kappa(1-\eta)\log(1/\kappa)\le L
 \le\kappa(1-\eta)(1-\log\kappa).
\]
下界用 \(\eta\log\eta\ge\eta-1\)。又 \(R_0\ge2-y_0^2\ge2-\kappa^2\)，由 \(2\sqrt{1+y_0^2}-2y_0\operatorname{arsinh}y_0\) 的导数与 \(\operatorname{arsinh}y_0\le y_0\) 得到。所以两支实部在全实轴严格正，且远端按 \(\cosh u\) 增长。对每个固定 \(\eta\in(0,1)\)，同样的界以稍松常数适用于每个正实 \(\kappa\) 的小复邻域。两个 Gamma 比值在 \(q=0\) 附近有有限非零极限，并在 \(q\) 大时趋近 1。由此积分分别给出实解析函数，反演原级数在 \(1/r=\eta\kappa^2<1\) 解析，恒等式由解析唯一性沿该区间延伸。严格地说，解析延续用于式 (1) 背后的带正因子的积分恒等式。该因子来自 Gamma 密度归一和变量替换，在所有正 \(\kappa\) 上有实解析的显式表达。

设 \(\theta=-\arg Z>0\)。由上述 \(R_0,L\) 界，固定 \(\kappa\) 时，\(\pi\kappa\eta\) 除以 \(2-\kappa^2-\kappa(1-\log\kappa)(1-\eta)\) 随 \(\eta\) 增加。因此
\[
 \tan\theta\le\frac{\pi\kappa}{2-\kappa^2}
 \le\frac{\pi\sqrt5}{9}<0.781,\qquad \theta<0.664.
 \tag{2}
\]
此外写 \(\arg\Delta=-\psi\)，有
\[
 0<\psi\le\arctan\left(\frac{\pi}{2\log(1/\kappa)}\right)
      \le\arctan\left(\frac{\pi}{\log5}\right)<1.1 .
 \tag{3}
\]

## 保留两支精确差的扇形

两个 \(q\) 积分同时旋至辐角 \(\theta\)。两支分母的实部在旋转扫过的扇形均严格正，因为初始位于右下象限，终点对于 \(Z+s\) 显然成立，对于次支再用 \(\arg(\Delta e^{\mathrm i\theta})=\theta-\psi\in(-\pi/2,\pi/2)\)。外弧由指数衰减控制，内弧由比值在原点有界控制。

令 \(z=e^{\mathrm i\theta}q\)（\(q>0\)）。Binet 公式的 Laplace 核为
\(K(t)=(e^t-1)^{-1}-1/t+1/2\)。它满足 \(K'>0\)、\(K'(\infty)=0\)、\(K''<0\)。确切地，\(K'=1/t^2-1/(4\sinh^2(t/2))>0\)。令 \(x=t/2\)，\(K''<0\) 等价于 \(\sinh^3 x>x^3\cosh x\)。后者的对数导数乘 \(x\sinh x\cosh x\) 是
\(x(3+2\sinh^2 x)-3\sinh x\cosh x\)，其导数为 \(4\sinh x(x\cosh x-\sinh x)>0\)，初值为零。由 Binet 公式及分部积分，
\[
 -z(\log\mathfrak s)'(z)=\int_0^\infty e^{-zt}K'(t)\,dt
           =\frac{1}{z}\int_0^\infty (1-e^{-zT})(-K''(T))\,dT .
 \tag{4}
\]
首式的模长不超过 \(1/2\)，因为 \(K(\infty)-K(0)=1/2\)。[Binet 的 Laplace 公式](https://dlmf.nist.gov/5.9.E10_2)

若 \(\arg z=\theta\)，则 \(\arg(1-e^{-zT})\le\theta\)，由
\( |\Im(1-e^{-x-\mathrm iy})|/\Re(1-e^{-x-\mathrm iy})\le |y|/(e^x-1)\)
可得。其幅角小于零只有在 \(T\Im z>\pi\) 后才可能发生，此时 \(\exp(-T\Re z)\le\exp(-\pi/\tan\theta)\)。由 (2)，负幅角绝对值小于 \(0.019\)，因为 \(1/(\exp(\pi/0.781)-1)<0.019\)。式 (4) 的正积分因而在 \([-\theta-0.019,0]\) 扇形。沿正尺度从 \(\eta\) 至 1 积分 (4)，得到同一扇形的 \(\log w(z)\)。

还可用 \(-\theta/2\le\arg w(z)\le0\)。为证此式，Binet 的反正切表示给 \(\Im\log\mathfrak s(z)\le0\)，因为 \(\arctan(t/z)\) 的虚部非正。沿圆弧积分 (4) 给 \(\Im\log\mathfrak s(z)\ge-\theta/2\)。应用于 \(d\kappa z,d\kappa\eta z\) 并相减，可知 \(|\Im\log w(z)|\le\theta/2\)，再用前段 \(\log w(z)\) 的扇形确定符号。所有对数沿正实轴定支。[Binet 的反正切公式](https://dlmf.nist.gov/5.9.E10)

在旋转后的射线上，括号精确等于
\[
  B(q)=w(z)\bigl[1+(-1)^e e^{-X(q)}\bigr],
  \qquad X(q)=d\Delta z+2\log w(z).
\]
由于 \(\arg(\Delta z)=\theta-\psi\)，有
\(|\arg X|\le\alpha=\max(\psi-\theta,\theta+0.019)\) 且 \(\Re X>0\)。对任一实号 \(+\) 或 \(-\)，\(|\arg(1\pm e^{-X})|\le|\arg X|\)。这是因为写 \(X=x+\mathrm iy\) 后，其虚实部绝对比至多 \(|y|/(e^x-1)\le |y|/x\)。所以 \(B(q)\ne0\) 并且
\[
 \big|\arg(e^{\mathrm i\theta/2}B(q))\big|
 \le\alpha+\theta/2\le\max(\psi,1.5\theta+0.019)<1.1 .
 \tag{5}
\]
式 (5) 将奇阶相减的真实小量留在 \(B(q)\) 内，以下的归一由其模长决定。

## 条件一阶矩与实投影

需要 \(u s'(u)\ge1.9\,s(u)\)。令 \(b=\tanh u_0\le1/\sqrt6<5/12\)。对于 \(u\ge0\)，\(\cosh u-1\) 与 \(\sinh u-u\) 的非负幂级数给 \(u s'(u)\ge2s(u)\)。对于 \(u=-t<0\)，置 \(C=\cosh t-1,\ D=\sinh t-t,\ U=t\sinh t-2C,\ V=tC-2D\)。则 \(C\ge D\) 且
\[
 U\ge t^4/12,\qquad V\le t^3/6+(6/5)U.
\]
验证第二式时，可将 \(U\) 的 \(t^{2m}\) 项记为 \(U_m\)。对 \(m\ge2\)，\(V\) 的 \(t^{2m+1}\) 项至多为 \((6/5)\sqrt{U_m U_{m+1}}\)，因为准确的平方比为
\((1+1/[4m(m-1)])(1+1/(2m+1))\le27/20<36/25\)。将这些项相加并单独加入 \(m=1\) 项即得。于是
\[
 U-bV\ge U/2-bt^3/6\ge -b^2t^2/6,\qquad
 C-bD\ge(1-b)t^2/2.
\]
这说明 \(u s'/s\ge2-b^2/[3(1-b)]\ge479/252>1.9\)。

旋转后的 (1) 提出 \(e^{\mathrm i(N+1/2)\theta}\)，余因子为
\[
 \int_0^\infty q^N e^{-dq|Z|}
 \int_{\mathbb R} e^{-dqs(u)\cos\theta}\,
      e^{\mathrm i\theta/2}B(q)e^{-\mathrm i dqs(u)\sin\theta}\,du\,dq .
 \tag{6}
\]
固定 \(q>0\)，按内层正权 \(e^{-dqs(u)\cos\theta}\) 归一。由分部积分及上面的 \(u s'\) 界，\(\mathbb E[dq s]\le1/(1.9\cos\theta)\)。再用 (5) 及 \(|e^{-\mathrm ix}-1|\le |x|\)，(6) 的实部相对于以 \(|B(q)|\) 代替两个相位因子的严格正质量，有下界
\[
       \cos(1.1)-\tan\theta/1.9
       \ge\cos(1.1)-0.781/1.9>0.04 .
\]
这一步不对 \(q\) 质量作渐近估计。整数相位点满足
\(e^{\mathrm i(N+1/2)\theta}=\mathrm i(-1)^{N+j}\)。将 (6) 的严格正投影乘回 (1) 的奇偶符号，即得定理。

## 小谱参数可推进到 \(r\ge a/4\)

若 \(a\ge64\)，上述定理仍适用于 \(r\ge a/4\) 内的所有整数相位点。此时 \(\eta\le1/64,\ \kappa\le2\)。下界
\[
 \frac{L}{\kappa}\ge\frac{63}{64}(1-\log2)-\frac{\log64}{64}>0.237
\]
给出 \(\psi<1.423\)。设 \(R_-=R_0-L\)，它在 \(\kappa\in(0,2]\) 随 \(\kappa\) 严格递减，因为
\[
 R_-'(\kappa)=(1-\eta)\log\kappa-\eta\log\eta
        -(1+\eta)\operatorname{arsinh}\bigl(\kappa(1+\eta)/2\bigr).
\]
具体地，在 \((0,1/2]\) 用 \(\log\kappa\le-\log2\)，在 \([1/2,1]\) 用 \(\operatorname{arsinh}(\kappa/2)\ge\operatorname{arsinh}(1/4)\)，在 \([1,2]\) 用 \(\operatorname{arsinh}(\kappa/2)-\log\kappa\ge\operatorname{arsinh}(1)-\log2>0.188\)。每段都可用 \(-\eta\log\eta\le\log64/64<0.065\)。在 \(\kappa=2\)，
\[
 R_-\ge 2\sqrt2-2\operatorname{arsinh}(1)
        -2\operatorname{arsinh}(65/64)/64-2(1-\log2)>0.42 .
\]
故 \(\tan\theta<0.234\)、\(\theta<0.230\)。两支积分实部仍严格正且 \(1/r=\eta\kappa^2\le1/16\)，故沿用第 1 节的解析延续和第 2 节的旋转。此时可在 (5) 使用较细的 \(\max(\psi-\theta/2,1.5\theta+0.019)\)。因 \(s\) 凸且 \(s(0)=0\)，直接用 \(us'(u)\ge s(u)\)。于是
\[
 \Re\text{〈(6) 的归一投影〉}
 \ge \cos(1.423-\theta/2)-\tan\theta>0.02 .
\]
最后的函数在 \(0\le\theta\le0.230\) 严格下降，代入 \(\theta=0.230\) 即见。第二候选角 \(1.5\theta+0.019\) 始终更小于 \(1.423-\theta/2\)。由同一奇偶因子完成判号。
