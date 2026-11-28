# 用 Barnes 连接公式覆盖剩余负轴

记 \(a>1,\ B=1+a,\ c=a/(a-1)^2,\ v=\sqrt a,\ P_{N,c}(x)=Q_N(x,c(1-x)),\ m=N+1/2\)。令 \(r>0\)，沿用负轴时间 \(h=h_a(r)=\log K(v)\)。本节证明，在
\[
 a\ge64,\qquad r\le a/4,\qquad h\ge3,\qquad N\ge400
\]
上，每个 \(m\arg(-h+i\pi)=j\pi\) 的相位点都有 \(\operatorname{sgn}P_{N,c}(-r)=(-1)^{j+1}\)。所有对数在右半平面取主支，负实部出现的值由文中指明的旋转确定。

## 1. 虚轴上的精确积分

对 \(s\) 定义
\[
 B_s(a,r)=\frac{(ar)^s s^{2s}\Gamma(1+as)}{\Gamma(1+s)\Gamma(1+Bs)}
   {}_0F_1(1+Bs;ar s^2),\qquad
 L_a(s)=\frac{\pi B_s(a,r)}{\sin(\pi s)} .
\]
两支的系数由节点积 \(\prod_{\ell=1}^{m_0}(1-v\ell/P)^{-1}(1+\ell/(vP))^{-1}\) 的两个实极点族得到。以 \(\mathcal C\) 表示按指数型时间取出的第 \(N\) 阶系数，精确式为
\[
 \mathcal C=
 -\frac{v^N}{\pi}\Re\int_0^\infty (it)^N
   \big[L_a(it)+(-1)^N a L_{1/a}(ait)\big]\,dt .
 \tag{1}
\]
原多项式 \(P_{N,c}(-r)\) 与 \(\mathcal C\) 的符号相反。两支的节点积与归一见[极点展开 §1](../第七轮/33-内部密度小模负轴的真实双波.md)及[谱线和物理时间 §1](../第八轮/08-正谱参数在负轴上的唯一主波.md)。

为核对 (1) 的适用范围，写
\[
 B_s(a,r)=e^{h s} N_a(s)\mathcal M_g(Bs),\quad
 N_a(s)=\frac{\sqrt a}{\pi\sqrt2}
 \frac{R(as)}{R(s)}\frac{R(Bs)}{R(2Bs)},\quad
 R(z)=\frac{\Gamma(1+z)}{\sqrt{2\pi z}(z/e)^z},
\]
其中 \(g=2\sqrt{ar}/B\)，\(\mathcal M_g(z)=\int_{-1}^1 e^{-z t_g(u)}(1-u^2)^{-1/2}\,du\)，\(t_g(u)\ge0\) 如[共用 Beta 变换](../第十二轮/负轴左半时间窗的共用Beta判号.md)。将 \(h\) 暂时独立视作变量，固定 \(a,g\)。用 \(-1/(2\pi i)\) 乘沿 \(\Re s=1/2\) 向上的积分。对 \(h<0\) 向右顺时针闭合，取各正整数的留数 \((-1)^j B_j(a,r)\)，复原原级数。对所有实 \(h\)，此积分仍给出同一物理延拓。确切地说，它在 \(|\Im h|<\pi\) 上全纯，和 Beta 叠加 \(\int_{-1}^1 C_a(-e^{h-Bt_g(u)})(1-u^2)^{-1/2}\,du\) 相同，其中 \(C_a(Z)=\sum_{j\ge1}N_a(j)Z^j\) 的割线为 \([1,\infty)\)。这由同一条 Lindelöf 线对 \(C_a\) 的表示及 Fubini 直接得出。将 \(h\) 替换为实际的 \(h_a(r)+v t_{\rm time}\) 后即可逐次求导。沿实 \(r>0\) 局部解析延拓与原有理系数相同，因为在足够小的 \(r\) 处二者相等。这个延拓论证也适用于 \(1/a\) 的慢支。在任一实 \(r>0\) 的充分小复邻域，\(h,g,z_0\) 解析，且 \(t_g(u)\) 的虚部作为 \(u\in(-1,1)\) 的函数一致趋于实参数处的零。因而 Lindelöf 核的虚轴指数衰减在该邻域保留。

将线压到虚轴时，\(\mathcal M_g(Bs)\) 在闭右半平面模长不超过 \(\pi\)。归一 Gamma 因子在固定 \(a\) 下靠近原点有有限极限，在远端用 Stirling 有界。因此两条水平截线的积分指数衰减，靠近零的弧段为 \(O(|s|^N)\)。虚轴两半线互为共轭（计入 \(ds=i\,dt\) 后取实部）；慢支再作 \(s'=a s\)，其速度 \(-1/v\) 给出 (1) 的 \((-1)^N a\)。[割线上的物理核](../第七轮/33-内部密度小模负轴的真实双波.md)

## 2. 分离快支

置 \(w=-it\)，先在负虚轴计算，令 \(s=-w\) 的上岸满足 \(\log s=\log w+i\pi\)。Bessel 级数定义与 Gamma 反射给
\[
 L_a(s)=-(ar)^{(1-a)s/2}s^{(1-a)s}\Gamma(-s)\Gamma(1+as)I_{Bs}(2s\sqrt{ar}).
\]
在此公式代入 \(s=-w\) 及交换 \(a\) 后的 \(s'=aw\)。置
\[
 D(w)=(ar)^{(a-1)w/2}w^{(a-1)w}\Gamma(w)\Gamma(1-aw).
\]
第一项成为 \(-e^{-2\pi i w}D(w)I_{-Bw}(2w\sqrt{ar})\)，第二支的 \(a L_{1/a}(aw)\) 成为 \(D(w)I_{Bw}(2w\sqrt{ar})\)。于是
\[
 L_a(-w)+e^{-2\pi i w}a L_{1/a}(a w)
 =-\frac2\pi e^{-2\pi i w}D(w)\sin(\pi B w)K_{Bw}(2w\sqrt{ar}).
 \tag{2}
\]
这里使用 \(I_{-\nu}-I_\nu=(2/\pi)\sin(\pi\nu)K_\nu\)。在第四象限
\[
 \frac{\sin(\pi B w)}{\sin(\pi a w)}=e^{i\pi w}\,Q(w),\qquad
 Q(w)=\frac{1-e^{-2\pi i B w}}{1-e^{-2\pi i a w}}.
\]
这些等式只用 \(I_\nu\) 的级数、连接公式与 Gamma 反射。[NIST DLMF：\(I_\nu\) 定义](https://dlmf.nist.gov/10.25.E2) · [连接公式](https://dlmf.nist.gov/10.27.E2) · [Gamma 反射](https://dlmf.nist.gov/5.5.E3)

定义实量
\[
 \begin{split}
 A'&=\sqrt{B^2+4ar},\quad A=A'/2,\quad b=B/A',\\
 u_0&=\operatorname{arsinh}\!\big(B/(2\sqrt{ar})\big),\quad
 C_*=A'-Bu_0,\quad
 \ell=(a-1)\bigl(1+\tfrac12\log(ar)\bigr)-a\log a,\\
 S_b(u)&=2(\cosh u-1)+2b(\sinh u-u),\qquad
 J(w)=\int_{\mathbb R} e^{-w A S_b(u)}\,du .
 \end{split}
\]
沿实积分变量平移 \(u_0\) 后，\(2K_{Bw}(2w\sqrt{ar})=e^{-C_* w}J(w)\) 对 \(\Re w>0\) 成立。直接代入 \(u_0=\log((B+A')/(2\sqrt{ar}))\) 得 \(C_*-\ell=h\)。再用 \(\Gamma(1-aw)=\pi aw/[\sin(\pi aw)\Gamma(1+aw)]\) 可把 (2) 的右边写成
\[
 -\sqrt a\,e^{-(h+i\pi)w}Q(w)\mathcal R(w)J(w),\qquad
 \mathcal R(w)=R(w)/R(aw).
 \tag{3}
\]
其中 \((ar)^{(a-1)w/2}w^{(a-1)w}\Gamma(1+w)/\Gamma(1+aw)
 =a^{-1/2} e^{\ell w}\mathcal R(w)\)。[NIST DLMF：\(K_\nu\) 的实积分](https://dlmf.nist.gov/10.32.E9)

式 (1) 中余下的慢支为 \((-1)^N aL_{1/a}(ait)-e^{-2\pi t}aL_{1/a}(-ait)\)，保留在原虚轴。只旋转 (3)。记 \(\rho=\sqrt{h^2+\pi^2}\)，\(\theta=\arg(h+i\pi)=\arctan(\pi/h)\)，将 \(w\) 从负虚轴逆时针转到 \(-\theta\) 的射线。在中间闭扇形 \(\Re((h+i\pi)w)\ge\pi|w|\)。\(J(w)\) 的虚轴值取从右半平面到达的极限。其存在与圆弧估计可同时用分部积分证明：对 \(d>0\) 的两尾，积分的模长分别不超过 \(2/(|w|\cdot |(A S_b)'(\pm d)|)\)。这是因为 \((A S_b)''>0\)，且 \(1/(A S_b)'\) 在尾部单调趋零。取 \(d=|w|^{-1/2}\) 或 1，分别给出远端 \(O(|w|^{-1/2})\) 及近端 \(O(1+|w|^{-1})\)，常数可依赖于固定的 \(a,r\)。在同一扇形 \(Q,\mathcal R\) 的近端及远端均有界，故两端圆弧贡献均消失。

置
\[
 I=\int_{\arg w=-\theta}w^N e^{-(h+i\pi)w}Q(w)\mathcal R(w)J(w)\,dw ,
\]
射线朝外。由 \(dt=i\,dw\)，快支在 \(\mathcal C\) 中的贡献是
\((v^N\sqrt a/\pi)(-1)^{N+1}\Im I\)。令 \(U\) 服从形状参数 \(m\)、率参数 \(m\) 的 Gamma 分布，取 \(w=(m/\rho)Ue^{-i\theta}\)，定义 \(D_J(w)=J(w)/\sqrt{\pi/(Aw)}\)。归一式为
\[
 I=\sqrt{\pi/A}\,\Gamma(m)\rho^{-m} e^{-im\theta}
       \mathbb E\big[Q(w)\mathcal R(w)D_J(w)\big].
 \tag{4}
\]
在相位点 \(m\theta=(N-j+1/2)\pi\)，\(e^{-im\theta}=-i(-1)^{N-j}\)。因此 (4) 中正的实投影给快支符号 \((-1)^j\)。

## 3. 快支统一保号

由 \(h\le\log r+1+r\) 得 \(\rho/a<0.313\)。前一不等式用 \(h_a(r)=\log r+2-B\log(1+1/a)+\int_0^r h_{\mathrm{inc}}(x)\,dx\) 的 \(0<h_{\mathrm{inc}}\le 1\)，见 [Beta 判号 §1](../第十二轮/负轴左半时间窗的共用Beta判号.md)。后一个比值用 \(r\le a/4\)，而 \((\log(a/4)+1)/a,\ \pi/a\) 都在 \(a\ge64\) 递减，代 \(a=64\) 即得。还有 \(\cos\theta>0.69,\ \theta<0.81\)。在整数相位点，\(\theta\ge\pi/(2m)\)，故
\[
 \rho=\pi/\sin\theta\le\pi/\sin(\pi/(2m))<2.01m
\]
（用 \(\sin x\ge x-x^3/6\)）。令 \(\lambda=A|w|=AmU/\rho\)。在 \(U\ge1/2\)，有 \(\lambda>319\) 及 \(2\pi a\sin\theta\,|w|>15.6\)。指数几何商因此满足 \(|Q-1|<10^{-6}\)。对任意 \(U>0\)，同一个指数的模衰减参数超过 \(30U\)，由 \(1/(1-e^{-x})\le1+1/x\) 得 \(|Q|\le2+1/U\)。

当 \(|u|\le1/2\)，有 \(S_b(u)\ge (5/6)u^2,\ |S_b(u)-u^2|\le0.43|u|^3\)，对 \(b\in[0,1]\) 一致。下界可用 \(2(e^{-|u|}-1+|u|)\) 的三阶截断，误差上界用 \(\sum_{\nu\ge3}2|u|^\nu/\nu!\)，除以 \(|u|^3\) 后在 \(1/2\) 取最大。对 \(|u|\ge1/2\)，用同一最小作用量的切线给 \(S_b(u)\ge0.21+0.78(|u|-1/2)\)。在中段比较原指数与 Gaussian 指数，取连接 \(u^2\) 和 \(S_b(u)\) 的线段积分，得到归一误差
\[
 |D_J(w)-1|\le
 \frac{0.43}{((5/6)\,0.69)^2\sqrt{\pi\lambda}}
 +\frac{2e^{-0.69\lambda/4}}{0.69\sqrt{\pi\lambda}}
 +\frac{2e^{-0.21\cdot0.69\lambda}}{0.78\cdot0.69\sqrt{\pi\lambda}}.
\]
第二项只用 Gaussian 的远尾线性界 \(u^2\ge1/4+(|u|-1/2)\)，第三项为实际远尾。右边在 \(\lambda\ge319\) 小于 \(0.05\)。用中段的绝对值直接积分也给所有 \(\lambda>0\) 的粗界 \(|D_J(w)|\le 2+3/\sqrt\lambda\)。

Binet 的分部积分界 \(|z(\log R)'(z)|\le1/2\) 见[Beta 判号 §3](../第十二轮/负轴左半时间窗的共用Beta判号.md)。在上半右象限，Binet 的另一式 \(\log R(z)=2\int_0^\infty\arctan(t/z)/(e^{2\pi t}-1)\,dt\) 给 \(\Im\log R(z)\le0\)，因为 \(\operatorname{Re}(t/z)>0,\ \Im(t/z)\le0\) 时该反正切的虚部非正。由圆弧积分的导数界，从正实轴出发还得 \(\Im\log R(z)\ge-\arg(z)/2\)。共轭后，在第四象限各个 \(\log R\) 的虚部落在同一个长为 \(\theta/2\) 的区间。因此 \(\Re\mathcal R(w)\ge \cos(0.405)|\mathcal R(w)|>0.91|\mathcal R(w)|\)。[NIST DLMF：Binet 反正切式](https://dlmf.nist.gov/5.9.E10) · [Laplace 式](https://dlmf.nist.gov/5.9.E10_2)

记 \(\mathcal R_0=\mathcal R((m/\rho)e^{-i\theta})\)。在实轴 \(R\) 递减，故 \(|\mathcal R_0|\ge e^{-\theta}>0.44\)。逐因子沿射线伸缩的总对数导数界是 1，给出
\[
 \min(U,U^{-1})\le |\mathcal R(w)/\mathcal R_0|\le\max(U,U^{-1}).
\]
在 \(U\ge1/2\) 结合 \(Q,D_J\) 的近似得 \(\Re[Q\mathcal R D_J]>0.85|\mathcal R|\)。在 \([1/2,2]\) 上 \(|\mathcal R|\ge|\mathcal R_0|/2\)，且由 \(\mathbb E U=1,\ \mathrm{Var}(U)=1/m\) 得概率至少 \(1-4/m>0.99\)。对 \(U<1/2\)，先由 \(\lambda\ge m U/(2\cdot0.313)\) 得 \(|D_J|\le2+1/\sqrt U\)。因此 \(|Q\mathcal R D_J|\le 9|\mathcal R_0|U^{-3}\)。用形状参数 \(m-3\) 的 Gamma 分布及指数 Markov 界得
\[
 \mathbb E[U^{-3};U<1/2]\le
 \frac{m^3\Gamma(m-3)}{\Gamma(m)}\,e^{m/2}2^{-m+3}
 <9(e^{1/2}/2)^m .
\]
总实投影因此超过 \(0.41|\mathcal R_0|>0.18\)。[常数复算](verify_barnes_residual.py)

## 4. 慢支的绝对界

在当前区域 \(g\le1\)。令 \(p(\alpha)=t_g(\sin\alpha)\)，则在 \(-\pi/2<\alpha<\pi/2\) 有 \(p''=2\sec^2\alpha+g\sin\alpha\ge1\)。它在 \(\alpha_0=\arcsin z_0\) 唯一驻定。对实 \(y>0\) 令 \(d=y^{-1/2}\)，驻点两侧距驻点小于 \(d\) 的部分长至多 \(2d\)。对其余每侧，若非空，分部积分并用 \(p'\) 单调、在外边界发散，得模长至多 \(2/(yd)\)。所以 \(|\mathcal M_g(iy)|\le6/\sqrt y\)。由于 \(p''(\alpha_0)=2\sqrt{1+g^2}\)，定义 \(A_g=(1+g^2)^{-1/4}=\sqrt{B/A'}\)，归一变换 \(\mathcal M_g(iy)/(A_g\sqrt{\pi}(iy)^{-1/2})\) 的模长小于 5。

由虚轴 Gamma 比界，\(|\mathcal R(it)|\le6(1+t^{-1/2})\)，且 \(|R(iBt)/R(2iBt)|\le7\)。
从 \(aL_{1/a}(ait)\) 的精确 Beta 表示提出 \(\sqrt a\sqrt{\pi/A}\,t^{-1/2}e^{-\pi at}\)，余下因子包含上述两个 Gamma 比、归一 Beta 变换及 \(1/(1-e^{-2\pi at})\)。取后者 \(\le1+1/t\)，用 \((1+t^{-1/2})(1+t^{-1})\le (1+t^{-1/2})^2(1+t^{-1})\le 4(1+t^{-2})\)。两慢支之和仅再增加一倍，故其在 (1) 中的归一上界为
\[
 1800\left(\frac{\rho}{\pi a}\right)^m
  \left(1+\frac{(\pi a)^2}{(m-1)(m-2)}\right)
 < 1800(0.1^m+5\cdot0.1^{m-2})<0.001 .
\]
归一尺度含 \(v^N\sqrt a\sqrt{\pi/A}\,\Gamma(m)\rho^{-m}/\pi\)，与快支相同。中间不等式用 \(\rho/a<0.313,\ \rho<2.01m,\ m\ge400.5\)。所以快支严格支配，\(\mathcal C\) 的符号为 \((-1)^j\)，由 (1) 的归一得到所需结论。 [Gamma 比界](../第十二轮/负轴左半时间窗的共用Beta判号.md)
