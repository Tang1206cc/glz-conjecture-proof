# 正谱参数在负轴大模长端的 Gamma 极限

设 \(P_{N,c}(x)=Q_N(x,c(1-x))\)，\(c\) 取自 \((0,\infty)\) 的紧区间，\(N=2d+e\)，\(e\in\{0,1\}\)。沿用 \(v=\sqrt{1+1/(4c)}+1/(2\sqrt c)\)。对每个固定整数 \(J\ge0\)，当 \(N\) 充分大时，
\[
        r\ge r_J:=\frac{d^2}{v^2(J+\tfrac12)^2}
\]
内恰有 \(J\) 个 \(P_{N,c}(-r)\) 的实零点，均为单根。按 \(r\) 从大到小编号，第 \(j\) 个根满足
\[
        r_{N,j}=\frac{d^2}{v^2 j^2}\,(1+o(1))
              =\frac{N^2}{4v^2 j^2}\,(1+o(1)),\qquad 1\le j\le J .
                                                        \tag{1}
\]
阈值与余项在所取谱参数紧区间上一致。检验点 \(r_J\) 上
\[
        \operatorname{sgn}P_{N,c}(-r_J)=(-1)^{N-J+1}.
                                                        \tag{2}
\]
这是从负无穷开始的有限根数编号。

## 1. 反演节点的精确展开

记 \(p_n(m)=[u^n]\prod_{j=1}^m(1-ju-cj^2u^2)^{-1}\)，\(m\ge0\)。节点递推
\[
p_n(m)-p_n(m-1)=m p_{n-1}(m)+c m^2 p_{n-2}(m)
\]
及 \(p_0=1,\ p_{<0}=0\) 表明 \(p_n(m)\) 按 \(m\) 延拓为次数至多 \(2n\) 的多项式。归纳中对右端的多项式取离散原函数，由 \(p_n(0)=0\) 固定常数。递推对所有整数 \(m\) 成立，从 \(m=0\) 起逐步向左，得到
\[
        p_n(-K-1)=[u^n]\prod_{j=1}^K(1+ju-cj^2u^2),\qquad K\ge0.
\]
这里 \(m=0\) 的更新因子为 1。设 \(f_n(x)=\sum_{m\ge0}p_n(m)x^m\)，则 \(f_n=x(1-x)^{-2n-1}P_{n,c}(x)\) 对 \(n\ge1\) 成立。再由有理几何级数在 \(|x|>1\) 的展开，逐个对 \(x\partial_x\) 的幂作用，得到 \(f_n(x)=-\sum_{m\ge1}p_n(-m)x^{-m}\)。[第七轮第 51 篇，节点递推与 \(Q_N\) 的精确关系](../第七轮/51-总步数对角的双曲性归约与非正谱参数.md)

令 \(w=-1/x\)，用复变量 \(\tau\) 参数化 \(w=\tau^2/(cd^2)\)，定义
\[
 E_K(z)=\prod_{j=1}^K\left(1-\frac{z}{cj}-\frac{z^2}{cj^2}\right),
 \qquad M_{d,\ell}=\left(\frac{(d+\ell)!}{d!\,d^\ell}\right)^2.
\]
反转单个二次因子给出
\(p_N(-K-1)=(-c)^K(K!)^2[z^{2K-N}]E_K(z)\)。
代入 \(f_N\) 的外部展开，对 \(d\ge1\) 和 \(0<|w|<1\) 得
\[
 \begin{split}
 P_{N,c}(-1/w)&=-c^d(d!)^2 w^{d+1-2N}(1+w)^{2N+1}\,
                  \mathcal F_{d,e,c}(\tau),\\
 \mathcal F_{d,e,c}(\tau)
    &=\sum_{\ell\ge e}\tau^{2\ell} M_{d,\ell}
                      [z^{2\ell-e}]E_{d+\ell}(z).
 \end{split}                                                     \tag{3}
\]
第一式的非 \(\mathcal F\) 因子在 \(0<w<1\) 恒为负。第二式在 \(|\tau|<d\sqrt c\) 定义偶解析函数，且在原点至少有 \(2e\) 阶消失。

## 2. 奇偶投影与误差

任取固定 \(T>0\)。当 \(|\tau|\le T\) 时一致有
\[
 \mathcal F_{d,e,c}(\tau)=
 \frac{\tau^e}{2}\big(E_d(\tau)+(-1)^eE_d(-\tau)\big)+
 O\left(|\tau|^e\, d^{|\tau|/c}\frac{(\log d)^4}{d}\right).
                                                               \tag{4}
\]
等式右端余项是偶解析函数，在原点至少有 \(2e\) 阶消失。

为证 (4)，使用系数绝对值的逐项主控多项式
\[
\widehat E_K(z)=\prod_{j=1}^K
                   \left(1+\frac{z}{cj}+\frac{z^2}{cj^2}\right).
\]
对有界 \(\rho\ge0\)，有 \(\widehat E_K(\rho)\le C(K+1)^{\rho/c}\)，由 \(1+s\le e^s\) 及调和级数估计得出。置 \(L=\lfloor(\log d)^2\rfloor\)，\(\rho=|\tau|\)。当 \(\ell\le L\)，由 \(M_{d,\ell}=\prod_{j=1}^{\ell}(1+j/d)^2\) 得 \(M_{d,\ell}=1+O(L^2/d)\)。代价由 \(\rho^e\widehat E_{d+L}(\rho)\) 乘此误差控制。把 \(E_{d+\ell}\) 替换为 \(E_d\) 的系数绝对差，逐项由 \(\widehat E_{d+L}-\widehat E_d\) 控制，其在 \(\rho\) 的值为 \(O(d^{\rho/c}L/d)\)。因此前 \(L\) 项的两个误差均满足 (4)。

对 \(L<\ell\le d\)，有 \(M_{d,\ell}\le4^\ell\)。取固定半径 \(R=4(T+1)\)，用 \([z^m]\widehat E_K(z)\le R^{-m}\widehat E_K(R)\) 并提取 \(\rho^e\)。所得余和至多为 \(C_R\rho^e d^{R/c}\sum_{\ell>L}4^{-\ell}\)，比 (4) 的误差更小。用同一界控制 \(E_d\) 的奇偶投影中 \(\ell>L\) 的项即可，因为 \(E_d\) 的次数为 \(2d\)。

对 \(\ell>d\)，直接使用未反转的节点多项式。设 \(K=d+\ell\)，因 \(1+ju-cj^2u^2\) 可分为两个线性因子，且两个线性系数均至多为 \(Cj\)，有
\[
|p_N(-K-1)|\le \binom{2K}{N}(CK)^N\le (C' K^2/N)^N .
\]
由 \(d!\ge(d/\exp(1))^d\)，除以 \(c^d(d!)^2\) 后至多为 \(C_1^d d^e(1+\ell/d)^{4d+2e}\le C_2^\ell d^e\)。实际 (3) 中再乘 \(|w|^\ell=(\rho^2/(cd^2))^\ell\)。提取 \(\rho^e\) 后，这是比任何固定反幂都快的衰减尾和。三段合并得 (4)。

## 3. Gamma 极限与根数

置
\[
 \alpha=\frac{1+\sqrt{1+4c}}2,\qquad
 \lambda_\pm=\frac{1\pm\sqrt{1+4c}}{2c},\qquad
 G_c(\tau)=\frac{1}{\Gamma(1+\lambda_+\tau)\Gamma(1+\lambda_-\tau)} .
\]
有 \(-1/\lambda_-=\alpha=v\sqrt c\)。有限乘积给出
\[
 E_d(z)=\prod_{\sigma=\pm}
       \frac{\Gamma(d+1-\lambda_\sigma z)}
            {\Gamma(d+1)\Gamma(1-\lambda_\sigma z)}.
\]
在有界 \(z\) 上，两项 Gamma 比值各为 \(d^{-\lambda_\sigma z}(1+O(1/d))\)，余项一致。由 (4)，在
\(\Re\tau>0,\ |\tau|-\Re\tau<c_{\min}/2\)
的任意紧子集上，一致有
\[
 2(-1)^e\tau^{-e}d^{-\tau/c}\mathcal F_{d,e,c}(\tau)
                   \longrightarrow G_c(\tau).
                                                               \tag{5}
\]
其中 \(c_{\min}\) 为谱参数紧区间的左端点。\(E_d(-\tau)\) 给出极限，\(E_d(\tau)\) 乘归一因子后由 \(d^{-2\Re\tau/c}\) 衰减，(4) 的误差乘归一因子后是 \(O(d^{-1/2}(\log d)^4)\)。[NIST DLMF 5.11.13，Gamma 比值的渐近展开](https://dlmf.nist.gov/5.11.E13)

\(G_c(0)=1\)，其正实轴上的零点恰为 \(\alpha j\)，\(j=1,2,\ldots\)，均简单。对 \(\tau/\alpha\) 位于每个 \(j=1,\dots,J\) 附近的小圆盘，用 (5) 与 Rouché 定理可得圆盘中恰有一个简单根。圆盘选得关于实轴对称，且全部处于 (5) 的区域。由复共轭对称性，这个根为实根。圆盘可选为任意充分小的固定半径，因此 \(\tau_{d,j}/\alpha\to j\)，一致于谱参数紧区间。(5) 排除了正实轴上避开这些圆盘和原点的其余位置，直至 \(\tau=\alpha(J+\tfrac12)\)。

还需控制 \(\tau\downarrow0\)。取统一的小 \(t_0>0\)，当 \(0<t\le t_0\) 时 \(E_d(\pm t)>0\)，并且
\[
 \log E_d(\pm t)=\mp t H_d/c+O(t^2),\qquad
 H_d=\sum_{j=1}^d j^{-1} .
\]
因为每个对数因子的一次项之后由 \(O(t^2/j^2)\) 主控，所以余项一致，且 \(E_d(-t)\asymp d^{t/c}\)。对大 \(d\) 有
\(\log E_d(-t)-\log E_d(t)\ge a t\log d\)
及某个统一的 \(a>0\)。故 (4) 的主项的符号为 \((-1)^e\)，模长至少为
\[
 C^{-1} t^e d^{t/c}\bigl(\min(t\log d,1)\bigr)^e .
\]
当 \(t\ge1/\log d\) 时，这支配 (4) 的余项。当 \(t\le1/\log d\) 时，在圆 \(|\tau|=2/\log d\) 上将余项除以 \(\tau^{2e}\) 估计，再用最大模原理，得到实际余项
\(O(t^{2e}(\log d)^{4+e}/d)\)，小于主项的 \(t^{2e}(\log d)^e\) 量级。这就排除了 \(0<t\le t_0\) 的零点。

最后由 \(r=cd^2/\tau^2\) 得 (1) 和 \(r_J\) 处的精确根数。\(G_c\) 在 \(\tau=\alpha(J+\tfrac12)\) 的符号为 \((-1)^J\)，再结合 (3) 和 (5) 得 (2)。

## 4. 与主波相位的关系

沿用 \(T=(-h_v(r)+\mathrm i\pi)/v\)。显式式 (3) 给 \(h_v(r)=2v\sqrt r+O(\log r)\)，取 \(r=r_J\) 得
\[
   (N+\tfrac12)\arg T(r_J)=(N-J)\pi+O\!\left(\frac{\log N}{N}\right).
\]
因此该端点的实根编号和整数相位给出的符号完全对齐。这里 \(J\) 固定，结论控制 \(r\asymp N^2\) 到无穷的负轴端。以下用精确积分控制固定模长与此端之间的过渡区。[第七轮第 33 篇，时间端点的显式式 (3)](../第七轮/33-内部密度小模负轴的真实双波.md) · [第八轮第 08 篇，主端点与整数相位](../第八轮/08-正谱参数在负轴上的唯一主波.md)

## 5. 精确的双 Gamma 积分

记 \(A=\lambda_+=v/\sqrt c\)、\(B=-\lambda_-=1/(v\sqrt c)\)，于是 \(A>B>0\)。取独立的 Gamma 随机变量 \(X,Y\)，两者密度均为 \(x^d e^{-x}/\Gamma(d+1)\)；并定义
\[
 H(z;X,Y)=
        \frac{X^{-Az}Y^{Bz}}{\Gamma(1-Az)\Gamma(1+Bz)},\qquad
 \xi=\frac{\tau\sqrt{XY}}d .
\]
精确式 (3) 有另一表示。当 \(|\tau|/d\) 充分小时，
\[
 \mathcal F_{d,e,c}(\tau)=
  \frac12\mathbb E\!\left[
      \xi^e\bigl(H(\xi;X,Y)+(-1)^e H(-\xi;X,Y)\bigr)\right].
                                                               \tag{6}
\]
允许的 \(|\tau|/d\) 上界在谱参数紧区间上一致。

确实，Gamma 比值恒等式与 (3) 的 \(M_{d,\ell}\) 相乘后，抵消了两个 \(\Gamma(d+\ell+1)\) 分母，得到
\[
 M_{d,\ell} E_{d+\ell}(z)
       =\mathbb E[(XY/d^2)^\ell H(z;X,Y)]
\]
于 \(z=0\) 邻域成立。可在该邻域将 \([z^{2\ell-e}]\) 移到积分内。为将 \(\ell\) 求和也移到积分内，置 \(s=2|\tau|/d\)，在半径 \(R=s\sqrt{XY}=2|\xi|\) 的圆上估计 \(H\)。通用界
\[
 |\Gamma(1-\omega)^{-1}|
       \le C\exp(C|\omega|)(1+|\omega|)^{\Re\omega}
\]
由右半平面的一致 Stirling 公式得到。\(\Re\omega\le0\) 时直接应用于 \(1-\omega\)，\(\Re\omega\ge0\) 时先用反射公式转到 \(\Gamma(\omega)\sin(\pi\omega)/\pi\)，有界盘由连续性处理。因此
\[
 \sup_{|z|=R}|H(z;X,Y)|
 \le C\exp\!\left(CR+CR\big|\log((1+R)/X)\big|
                       +CR\big|\log((1+R)/Y)\big|\right).
\]
用 \(R\log(1+1/R)\le1\)、\(\sqrt{XY}|\log(X/Y)|\le C(X+Y)\)。后一式由设 \(X/Y=e^{2u}\) 后 \(2|u|\le C\cosh u\) 得到。上式遂至多为
\[
 C\exp\!\big(C s(1+|\log s|)(X+Y)\big).
\]
Cauchy 估计使 \(\sum_{\ell\ge e}|\xi|^{2\ell}|[z^{2\ell-e}]H|\) 至多为常数乘上式及 \(|\xi|^e\)。当 \(s\) 充分小时这是 Gamma 期望中的可积主函数。交换求和及积分后，在每个 \(X,Y\) 上取奇偶投影即可。[NIST DLMF 5.5.3，Gamma 反射公式](https://dlmf.nist.gov/5.5.E3) · [NIST DLMF 5.11.1，扇形内的 Stirling 展开](https://dlmf.nist.gov/5.11.E1)

## 6. 从 Gamma 积分到负轴移动区间的统一判号

取 \(b=\sqrt{c/r}\)，所以 \(\tau=db\)。谱参数仍取自固定正紧区间，以下取 \(r\ge r_0\)，其中 \(r_0\) 是依赖于该紧区间的固定大数。置
\[
 D_b=(A-B)(1-\log b)-A\log A+B\log B,\qquad
 u_0=\operatorname{arsinh}\bigl(b(A+B)/2\bigr).
\]
用反射公式，(6) 右端为 \(\tfrac12(\Im I_++(-1)^e\Im I_-)\)，其中
\[
 \begin{split}
 I_-&=\mathbb E\left[\xi^e X^{A\xi}Y^{-B\xi}
              \frac{\Gamma(B\xi)e^{\mathrm i\pi B\xi}}
                   {\pi\Gamma(1+A\xi)}\right],\\
 I_+&=\mathbb E\left[\xi^e X^{-A\xi}Y^{B\xi}
              \frac{\Gamma(A\xi)e^{\mathrm i\pi A\xi}}
                   {\pi\Gamma(1+B\xi)}\right].
 \end{split}                                                     \tag{7}
\]
这两个复积分也绝对收敛。以下估计同时给出这一点。令 \(X=dq e^u,\ Y=dq e^{-u}\)，\(q>0,\ u\in\mathbb R\)，于是 \(\xi=dbq\)，Jacobian 为 \(2d^2q\)。对负支使用
\[
 \frac{\Gamma(Bz)}{\Gamma(1+Az)}
   =\frac{\exp\!\big(z[B\log(Bz)-A\log(Az)+A-B]\big)}
          {\sqrt{AB}\,z}\,(1+\epsilon_-(z)).
\]
在 \(|\arg z|\le\pi/6\) 上有 \(|\epsilon_-(z)|\le C/|z|\)。大 \(z\) 由一致 Stirling 公式得到，小 \(z\) 时去掉显式的 \(1/z\) 后比值有界，紧环由连续性处理。正支交换 \(A,B\) 即得对应的 \(\epsilon_+\) 估计。代入后设
\[
 \begin{split}
 C_-(u)&=2\cosh u-b[D_b+(A+B)u]-\mathrm i\pi b B,\\
 C_+(u)&=2\cosh u+b[D_b+(A+B)u]-\mathrm i\pi b A.
 \end{split}                                                      \tag{8}
\]
对两支，\(q\) 的积分除去共同正因子后都恰为
\[
\int_0^\infty q^N e^{-d C_\pm(u)q}\big(1+\epsilon_\pm(dbq)\big)\,dq .
                                                               \tag{9}
\]
\(C_\pm\) 的实部在 \(u_\pm=\mp u_0\) 取最小值。其中 \(C_-\) 的最小点为 \(u_0\)，\(C_+\) 的为 \(-u_0\)。实部二阶导数是 \(2\cosh u\ge2\)。由于 \(bD_b\to0\) 且 \(u_0\to0\)，增大固定 \(r_0\) 后，所有 \(u\) 上的实部有统一正下界，\(|\arg C_\pm(u)|<\pi/6\)。将 \(q\) 积分旋转到辐角 \(-\arg C_\pm(u)\)。靠近 \(q=0\) 的小圆贡献趋零，因为 \(\epsilon_\pm(dbq)=O(1/(db|q|))\) 且 \(N\ge1\)。外弧因 \(\Re(C_\pm(u)q)\) 有固定正余弦而趋零。在新射线上，主积分等于 \(\Gamma(N+1)/(d C_\pm(u))^{N+1}\)。余项与主积分模长的比值至多为
\[
   \frac{C}{db}\,
   \frac{\Gamma(N)(d|C_\pm(u)|)^{-N}}
        {\Gamma(N+1)(d|C_\pm(u)|)^{-N-1}}
         \le \frac{C'|C_\pm(u)|}{db}.
                                                               \tag{10}
\]

写 \(C_{\pm,0}=C_\pm(u_\pm)\)。在全部实 \(u\) 上有
\[
 \frac{|C_\pm(u)|}{|C_{\pm,0}|}\ge1+\delta (u-u_\pm)^2
                                                               \tag{11}
\]
及统一 \(\delta>0\)。这是由各个实部至少增加 \((u-u_\pm)^2\)、虚部保持常数，以及 \(|C_{\pm,0}|\) 的一致上下界得到。把 (10) 的绝对误差对 \(u\) 积分，利用 (11)，除去 (9) 的共同 Gamma 因子后至多是
\[
       \frac{C}{db\sqrt N}\,|C_{\pm,0}|^{-N-1/2}.
                                                               \tag{12}
\]
主积分的结果为
\[
 \int_{\mathbb R} C_\pm(u)^{-N-1}\,du
  =\sqrt{\frac{2\pi}{(N+1)\,2\cosh u_0}}\,
     C_{\pm,0}^{-N-1/2}\big(1+O(N^{-1/5})\big).                  \tag{13}
\]
具体地，以 \(w=u-u_\pm\) 展开
\(\log(C_\pm(u)/C_{\pm,0})
   =(2\cosh u_0)w^2/(2C_{\pm,0})+O(|w|^3)\)。
二次系数实部有统一正下界，在 \(|w|\le N^{-2/5}\) 上，指数误差是 \(O(N^{-1/5})\)，可以以绝对 Gaussian 积分估计。Gaussian 主积分的模长与这个绝对积分具有相同量级。外部积分由 (11) 得指数小界，例如对 \(|w|>N^{-2/5}\) 抽出 \((1+\delta N^{-4/5})^{-N/2}\)，剩余因子积分是 \(O(N^{-1/2})\)。由正实部的复 Gaussian 恒等式得 (13)。式 (12)、(13) 表明，\(I_\pm\) 是 \(C_{\pm,0}^{-N-1/2}\) 乘共同正因子，其复误差以各自包络为基准是 \(O(N^{-1/5}+(db)^{-1})\)。

第 33 篇显式的 \(h_v\) 恰好给出同一相位。具体地，
\[
 C_{-,0}=bB(h_v-\mathrm i\pi),\qquad
 C_{+,0}=bA(h_{1/v}-\mathrm i\pi).                               \tag{14}
\]
可令 \(a=v^2\)、\(A_0=(v+1/v)/2\)、\(b_0=\sqrt{r+A_0^2}\) 直接核对。此时 \(u_0=\log((b_0+A_0)/\sqrt r)\)、\(A/B=a\)、\(1/(bB)=v\sqrt r\)。因此
\[
 \frac{\Re C_{-,0}}{bB}
     =2v b_0+1-a+\log r+(1+a)\log\frac{v}{A_0+b_0},
\]
即所列 \(h_v\)；交换 \(A,B\)、\(v,1/v\)，并反演 \(u\)，即得另一支。[第七轮第 33 篇，式 (3)](../第七轮/33-内部密度小模负轴的真实双波.md)

在 \(r\ge r_0\) 上可取 \(D_b\ge1\)。于是 \(C_{+,0}\) 的实部比 \(C_{-,0}\) 大 \(2bD_b\)，其虚部的模长也更大，由统一上下界有 \(|C_{+,0}|/|C_{-,0}|\ge1+\kappa b\)。故当 \(db\ge M\) 时，正支对负支包络的比为 \(O(\exp(-\kappa' db))\)，取 \(M\) 充分大后可统一压低。对 \(T=(-h_v+\mathrm i\pi)/v\)，式 (14) 给 \(\arg C_{-,0}=\arg T-\pi\)。因此
\[
 \Im C_{-,0}^{-N-1/2}
   =(-1)^N |C_{-,0}|^{-N-1/2}\cos((N+\tfrac12)\arg T).
\]
将 (12)、(13) 的余项及次支压低至主包络的一半以下。\(e\equiv N\bmod 2\)，(7) 的奇偶符号和 (3) 的负前因子给出
\[
 \operatorname{sgn} P_{N,c}(-r)=(-1)^{j+1}
 \quad\text{若 }(N+\tfrac12)\arg T(r)=j\pi,\quad
 r\ge r_0,\quad d\sqrt{c/r}\ge M .                              \tag{15}
\]
此阈值与充分大 \(N\) 的条件在谱参数紧区间上一致。

## 7. 负实轴的根数下界

**结论。** 取任意 \(0<c_{\min}\le c_{\max}<\infty\)。对全部 \(c\in[c_{\min},c_{\max}]\) 及充分大的 \(N\)，\(P_{N,c}\) 至少有 \(N-1\) 个互异的严格负实根。

选择固定 \(J\) 使 \(\min_c v\sqrt c\,(J+\tfrac12)>M\)。由第 3 节可在 \(r\ge r_J\) 得 \(J\) 个单根，且 \(r_J\) 的值有 \((-1)^{N-J+1}\) 符号。选 \(L=\lfloor\sqrt N/2\rfloor\) 并取第八轮第 08 篇的最外近零编号点。它之前有 \(L-1\) 个单根，其本身符号为 \((-1)^{L+1}\)，相位 \(L\pi+o(1)\)。相位严格递增，依次取中间整数相位 \(j=L+1,\ldots,N-J-1\) 各自对应的 \(r\)。小模长移动区间沿用第 08 篇的 Poisson 求和判号，固定模长沿用同篇的主波转移，大模长用 (15)。这些窗口可在固定模长区间重叠，小模长的首个整数相位点位于第 08 篇窗口以内，大模长的末个整数相位点小于 \(r_J\)。这些点的值依次为 \((-1)^{j+1}\)。任意相邻检验点之间至少有一个零点。所以中间另得 \(N-J-L\) 个相异负实根，连同两端至少有 \(N-1\) 个。此处获得的是负实根下界。对于完整谱线还需 \(x>1\) 的全数根、\(c\) 随 \(N\) 趋向两端的统一控制，以及所有未被证书覆盖的有限阶。[第八轮第 08 篇，近零编号、小模长与固定模长判号](../第八轮/08-正谱参数在负轴上的唯一主波.md)
