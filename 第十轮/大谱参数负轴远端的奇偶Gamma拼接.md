# 谱参数趋无穷时负轴的移动区间及远端编号

记 \(P_{N,c}(x)=Q_N(x,c(1-x))\)、\(N=2d+e\)、\(e\in\{0,1\}\)。令 \(r=-x>0\)，\(v=\sqrt{1+1/(4c)}+1/(2\sqrt c)=e^\gamma\)，\(p=r^{-1/2}\)，\(g=dp\)。主时间仍为 \(T=(-h_v(r)+i\pi)/v\)。

**结论。** 可取固定充分大的 \(R,M\)，使 \(r\ge R,\ g\ge M\)、\(c\) 充分大、\(N\) 充分大时，
\[
 (N+\tfrac12)\arg T=j\pi
     \quad\Longrightarrow\quad
 \operatorname{sgn}P_{N,c}(-r)=(-1)^{j+1}.
\]
此外，在任意联合极限 \(c\to\infty,\ N\to\infty\) 上，固定 \(j\ge0\) 的检验点 \(r_j=d^2/(j+1/2)^2\) 严格满足 \(\operatorname{sgn}P_{N,c}(-r_j)=(-1)^{N+j+1}\)。两者接好从负无穷开始的绝对根编号。

## 1. 精确的对称双 Gamma 形式

使用第九轮负轴双 Gamma 期望与反射公式。该期望在 \(r\ge R\) 时一致有效，即使 \(c\) 无上界。其级数交换只需 \(Ab,Bb\) 足够小，其中 \(A=v/\sqrt c,\ B=1/(v\sqrt c),\ b=\sqrt{c/r}\)，现在 \(Ab=pe^\gamma,\ Bb=pe^{-\gamma}\)。具体地，在估计倒 Gamma 因子时分别使用复变量 \(Az,Bz\)，给出 \(C\exp[Cp(1+|\log p|)(X+Y)]\) 的 Cauchy 主控，原单位率的 Gamma 密度吸收此增长。这与[小谱参数负轴第 3 节](小谱参数负轴远端与Gamma转折.md)的分开缩放相同。[第九轮的精确双 Gamma 期望](../第九轮/负轴大模长端的Gamma极限.md)

设
\[
 \begin{split}
 u_0&=\operatorname{arsinh}(p\cosh\gamma),&
 S_\gamma(u)&=2\cosh u-2p\cosh\gamma\,u,\\
 W_\gamma&=p\big[2\sinh\gamma(1+\tfrac12\log r)-2\gamma\cosh\gamma\big],&
 C_\gamma(u)&=S_\gamma(u)-W_\gamma-i\pi p e^{-\gamma},\\
 Z_\gamma&=C_\gamma(u_0),&
 \mathfrak s(z)&=\Gamma(1+z)/[\sqrt{2\pi z}(z/\exp(1))^z].
 \end{split}
\]
\(W_\gamma\) 就是原实部公式中的 \(b D_b\)；在 \(0<\gamma\le\gamma_0\)、\(r\ge R\) 一致有 \(W_\gamma\asymp p\gamma\log r>0\)。这是由 \(2\sinh\gamma=\Theta(\gamma)\) 和 \(\sinh\gamma-\gamma\cosh\gamma=O(\gamma^3)\) 直接见到。正支作 \(u\mapsto-u\) 后与负支只差 \(\gamma\mapsto-\gamma\)。去掉两个积分的同一个正因子，可写
\[
 {\cal I}(\gamma)=\int_{\mathbb R}\int_0^\infty
   q^N e^{-dq C_\gamma(u)}
   \frac{\mathfrak s(g e^{-\gamma}q)}
        {\mathfrak s(g e^\gamma q)}\,dq\,du,\qquad
 \operatorname{sgn}P_{N,c}(-r)
    =(-1)^{N+1}\operatorname{sgn}\Im[{\cal I}(\gamma)+(-1)^e{\cal I}(-\gamma)].
 \tag{1}
\]
这里奇偶因子来自第九轮式 (3)、(7)，因为其中的反射组合是 \(2^{-1}(\Im I_++(-1)^e\Im I_-)\)。驻点值满足
\[
 Z_\gamma=pe^{-\gamma}[h_v(r)-i\pi],\qquad \arg Z_\gamma=\arg T-\pi
 \tag{2}
\]
由第九轮式 (14) 得到。

## 2. 复一致误差与奇阶相消

对固定的小复圆盘 \(|\gamma|\le 2\gamma_0\)，(1) 中 \({\cal I}(\gamma)\) 的积分定义全纯函数。这用 \(\Re C_\gamma(u)\) 在实 \(u\) 轴上一致为正及无穷远的双曲余弦增长，振幅的 Gamma 参数均处在右扇形。把 \(u\) 轴移动到 \(u_0+\mathbb R\)。中间水平轮廓的指数实部仍有同样增长，故可先在原正 \(q\) 积分上作此位移。对 \(z\in\mathbb R\) 有精确恒等式
\[
 C_\gamma(u_0+z)-Z_\gamma
   =2\cosh u_0(\cosh z-1)+2\sinh u_0(\sinh z-z).
\]
\(|\sinh z-z|\le\cosh z-1\)，\(\sinh u_0=O(p)\)，且 \(Z_\gamma=2+O(p(1+\log r))\) 和 \(\cosh u_0=1+O(p^2)\)。于是 \(|C_\gamma(u_0+z)/Z_\gamma|\ge1+k z^2\)，二次系数 \(\cosh u_0/Z_\gamma\) 实部有正下界。轮廓上的 \(C_\gamma\) 在 \(|\arg C|<\pi/6\)，取 \(R\) 充分大即可。沿旋后的 \(q\) 射线，在 \(|\arg q|\le\pi/6\) 上，一致有 Gamma 比值 \(1+O((g|q|)^{-1})\)。当 \(g|q|\ge1\) 用 Stirling，当 \(g|q|\le1\) 用两个近零参数模长可比以及 \(\mathfrak s(z)\asymp z^{-1/2}\)。因此第九轮的旋转和 Gaussian 误差估计适用，给出精确分解
\[
 {\cal I}(\gamma)
 =K(\gamma)\,Z_\gamma^{-N-1/2}(1+E(\gamma)),\qquad
 K(\gamma)=\frac{\Gamma(N+1)}{d^{N+1}}
       \sqrt{\frac{\pi}{(N+1)\cosh u_0}},\qquad
 |E(\gamma)|=O(g^{-1}+N^{-1/5}).
 \tag{3}
\]
例如，在 \(|z|\le N^{-2/5}\) 上作指数的二次展开，余项 \(O(N|z|^3)\)；外段使用统一 \(1+kz^2\) 界。对振幅余项先作 \(q\) 积分，所添的一次 \(|C_\gamma|\) 可用同样的 \(u\) 包络吸收。所有误差都在上述整个复 \(\gamma\) 圆盘一致。\(K\) 全纯、无零、关于 \(\gamma\) 为偶函数，实参数时严格正。由于 \(E\) 是一个全纯比值，缩至 \(|\gamma|\le\gamma_0\) 后，Cauchy 公式亦给 \(|E'(\gamma)|=O(g^{-1}+N^{-1/5})\)。这在 \(\gamma\) 极小时仍适用。[NIST DLMF，Stirling 公式](https://dlmf.nist.gov/5.11.E1)

为量化两支之比，记 \(m=N+1/2\) 和 \(S=(Z_{-\gamma}/Z_\gamma)^{-m}=\exp(-D+iL)\)，对数沿实参数连续取值。令 \(R_0=S_\gamma(u_0)=2+O(p^2)\)。由
\[
 |Z_{-\gamma}|^2-|Z_\gamma|^2
 =4R_0 W_\gamma+\pi^2p^2(e^{2\gamma}-e^{-2\gamma})
\]
可知 \(D\ge kmp\gamma\log r\)。两者的虚部差为 \(O(p\gamma)\)，实部差只在 \(\arg\) 导数中多乘 \(O(p)\)。故 \(|L|\le Kmp\gamma\)，于是 \(|L|\le K'D/\log r\)。

在主相位检验点，(2) 给 \(Z_\gamma^{-m}=i(-1)^{N+j}|Z_\gamma|^{-m}\)。对偶阶，\(\Re(1+S)\) 有固定正下界：若 \(D\ge1\)，使用 \(1-e^{-D}\)；若 \(D<1\)，由 \(R\) 大而有 \(\cos L>0\)。加上 (3) 的两误差，主实部仍严格正。对奇阶，将两波因子写作
\[
 (1-S)(1+E(\gamma))+S(E(\gamma)-E(-\gamma)).
\]
\(\Re(1-S)\ge1-e^{-D}\)，且 \(|1-S|\le C(1-e^{-D})\)，后者由 \(|L|\le C D\) 及 \(D e^{-D}\le1-e^{-D}\) 得出。第一误差相对 \(1-e^{-D}\) 至多 \(O(g^{-1}+N^{-1/5})\)。第二误差由一致导数界给出
\[
 \frac{|S|\, |E(\gamma)-E(-\gamma)|}{1-e^{-D}}
 \le C(g^{-1}+N^{-1/5})\,\frac{\gamma}{D}
 \le \frac{C(g^{-1}+N^{-1/5})}{mp\log r}.
\]
因此在任意小正 \(\gamma\) 上仍严格保号，不要求 \(N\gamma\) 或 \(N p\gamma\) 有正下界。由 (1) 得所称整数相位符号。

## 3. 有界 \(g\) 时的精确奇偶归一

针对 \(r_j=d^2/(j+1/2)^2\)，保留正实 \(q\) 射线，取 \(g=\mu=j+1/2\) 固定。写
\[
 U_\gamma(q)=
    \frac{\mathfrak s(\mu e^{-\gamma}q)}{\mathfrak s(\mu e^\gamma q)}
        \exp(i\pi\mu e^{-\gamma}q),\qquad
 D_q=dW_\gamma q .
\]
则 (1) 中一对积分的共同实权是 \(q^N \exp(-dq S_\gamma(u))\)，括号为 \(e^{D_q}U_\gamma(q)+(-1)^e e^{-D_q}U_{-\gamma}(q)\)。两部分分别展开为
\[
 \begin{cases}
 2\cosh D_q\, U_\gamma(q)
     +e^{-D_q}[U_{-\gamma}(q)-U_\gamma(q)],&e=0,\\
 2\sinh D_q\, U_\gamma(q)
     +e^{-D_q}[U_\gamma(q)-U_{-\gamma}(q)],&e=1.
 \end{cases}
 \tag{4}
\]
对于 \(q>0\) 一致有 \(|U_\gamma(q)|\le C_\mu\) 及
\(|U_\gamma(q)-U_{-\gamma}(q)|\le C_\mu\gamma(1+q)\)。第一条来自两个 Gamma 参数可比，第二条对实 \(\gamma\) 求导即可，因为 \(z(\log\mathfrak s(z))'\) 在 \(z>0\) 有界，由近零展开、无穷 Stirling 和中间紧性得到。

在共同实权乘 \(\cosh D_q\) 或 \(\sinh D_q\) 后归一为概率。两种概率都在 \(q=1+o(1)\) 集中。对 \(\cosh\) 这是两个率 \(d[S_\gamma(u)\mp W_\gamma]\) 的 Gamma 积分之和。对 \(\sinh\) 用
\(\sinh D_q=(D_q/2)\int_{-1}^1e^{tD_q}dt\)，得到形状 \(N+2\)、率 \(d[S_\gamma(u)-tW_\gamma]\) 的正混合。两个情形中，每个 \(u\) 边缘权的模是 \([S_\gamma(u)-tW_\gamma]^{-N-O(1)}\) 的正幂，围绕 \(u_0\) 具有一致 Gaussian 集中。\(p=\mu/d\to0\)，\(W_\gamma=o(1)\)，率在驻点等于 \(d(2+o(1))\) 一致。因此条件 Gamma 平均趋于 1、方差趋于零，且混合仍集中。\(U_\gamma(q)\) 对这一概率的平均于是趋于 \(e^{i\pi\mu}\)。

剩下 (4) 中的误差。相对偶阶正权总质量，误差是 \(O_\mu(\gamma)\)，因为 \(e^{-D_q}\le1\) 且 \(\cosh D_q\ge1\)。奇阶用 \(\sinh D_q\ge D_q\) 给相对界 \(C_\mu\gamma/(d W_\gamma)=O_\mu(1/\log r)\)：原实权的 \(q\) 均值趋 1，同样由 \(t=0\) 的 Gamma 集中。因此 (1) 给严格符号 \((-1)^{N+1}\operatorname{sgn}\sin(\pi\mu)=(-1)^{N+j+1}\)。此处即使 \(\gamma\log r\to0\)，振幅也经精确正因子归一，故没有把两个相近的余项直接相减。

## 4. 拼接

取充分大的固定整数 \(J\) 使 \(J+1/2>M\)。检验点 \(r_j\)、\(0\le j\le J\)，给负无穷端 \(J\) 个不同实根。在 \(r_J\) 有 \(h_v(r_J)=2v\sqrt{r_J}+O(\log r_J)\)，故
\[
 (N+\tfrac12)\arg T(r_J)=(N-J)\pi+o(1)
\]
沿 \(v\to1,\ N\to\infty\) 成立，且相应符号完全吻合。\(r\) 从 \(r_J\) 向内到固定 \(R\) 时，\(g\) 只会增大，全部整数相位采用第 2 节判号。于是与固定模长处以同一快支相位标记的计数相接。

在 \(N=64,65,128,129,256,257\) 与 \(c=10^2,10^8,10^{40}\) 的组合上，使用近似定位再有理化的中段点与精确有理远端点，整系数递推共通过 1,069 次严格符号复查。脚本以参数 --large 执行这些组合。[精确整数符号脚本](verify_negative_tail_phases.py)
