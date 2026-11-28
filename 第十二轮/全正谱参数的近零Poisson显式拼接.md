# 全正谱参数的近零 Poisson 显式拼接

令 \(a=(\sqrt{1+1/(4c)}+1/(2\sqrt c))^2>1\)、\(p=\log a\)、\(M=N+\tfrac12\)，并写
\[
 K_0(b)=e^2(b/(1+b))^{1+b},\qquad
 H=-\log(K_0(a)r),\qquad
 \Phi(r)=M\arg(-h_v(r)+i\pi),\qquad v=\sqrt a .
\]
这里 \(h_v\) 是真实快波的端点，\(0\le h_v(r)-\log(K_0(a)r)\le r\)。本文证明：对每个 \(N\ge364\)、每个 \(c>0\)，若
\[
                    \log(16N)\le H\le\tfrac94\sqrt N,\qquad \Phi(r)=j\pi,
\]
则 \(\operatorname{sgn}P_{N,c}(-r)=(-1)^{j+1}\)。因此可将[已有近零 Rouché 证书](../第十轮/全正谱参数的显式近零根编号.md)从序号 \(\lfloor\sqrt N/2\rfloor\) 接到序号
\[
       J_N=\left\lfloor\frac{N+1/2}{\pi}
              \arctan\!\frac{\pi}{\log(16N)}\right\rfloor .
\]
所得近零端至少包含 \(J_N-1\) 个不同负实根。判号窗使用真实相位，便于向较大模长继续接续。

## 1. 精确 Fourier 积分

沿用[真实两波指数式](../第七轮/33-内部密度小模负轴的真实双波.md)与[谱线的负号归一](../第八轮/08-正谱参数在负轴上的唯一主波.md)。对 \(b>0,\ \Re q>0\) 定义
\[
\begin{split}
 \mathfrak s(z)&=\Gamma(1+z)/\bigl(\sqrt{2\pi z}(z/e)^z\bigr),\\
 D_b(q)&=\mathfrak s(bq)/[\mathfrak s(q)\mathfrak s((1+b)q)],\\
 F_b(q)&={}_0F_1((1+b)q+1;bq^2r),\qquad
 H_b=-\log(K_0(b)r),\quad W_{b,m}=H_b+i\pi m.
\end{split}
\]
两波中的正整数频率系数精确为
\[
 B_\ell(b,r)=
   (K_0(b)r)^\ell\ell^{-1/2}\sqrt{\frac{b}{2\pi(1+b)}}
                            D_b(\ell)F_b(\ell).
\]
这由下降阶乘系数的三个 Gamma 因子直接消去主幂得到。使用 \((-1)^\ell\) 的 Poisson 公式，把两波分别化为奇数 \(m\) 的 Fourier 积分。对每个 \(m\) 把 \(q\) 从正轴旋至方向 \(-\arg W_{b,m}\)，则其 \(q\) 积分恰为
\[
 \Gamma(M) W_{b,m}^{-M} A_m(b),\qquad
 A_m(b)=\mathbb E[D_b(X/W_{b,m})F_b(X/W_{b,m})],
 \quad X\sim {\rm Gamma}(M,1).
 \tag{1}
\]
在右半面，分母的 \(|(1+b)q+j|\ge(1+b)|q|\) 对整数 \(j\ge1\) 成立，所以 \(|F_b(q)|\le e^{r|q|}\)。下节给出对 \(q\) 一致的 \(D_b\) 界。于是旋转中有共同的无穷远指数衰减，因为 \(H_b\ge H>r\)，且原点小圆消失。Poisson 公式也可直接用：把正半轴的积分函数在负半轴置零，原点的两阶连续性由 \(q^{M-1}\) 和上述扇形界决定，两阶导数可积，因而 Fourier 级数绝对收敛。

令 \(\epsilon=(-1)^N\)，将快支提出，正负 \(m\) 按共轭合并。在略去公用正倍数及最终的负号后，实际谱线的符号由
\[
 \Re\sum_{m\ge1,\ m\ {\rm odd}}
       W_{a,m}^{-M}\bigl(A_m(a)+\epsilon\rho_m A_m(1/a)\bigr),
 \qquad
 \rho_m=e^{-Mp}(W_{a,m}/W_{1/a,m})^M
 \tag{2}
\]
决定。额外的 \(e^{-p/2}\) 来自两个首系数
\(\sqrt{b/(2\pi(1+b))}\) 的比。所有幂次均由右半面的解析对数确定。

## 2. Gamma 振幅的显式界

Binet 的核 \(K(t)=\tfrac12\coth(t/2)-1/t\) 在 \(t>0\) 上从 0 递增至 \(1/2\)，而 \(K(t)/t\) 从 \(1/12\) 递减至 0。后一单调性由双曲余切的部分分式逐项给出。分别对 Binet 公式及其导数分部积分，得
\[
     |\log\mathfrak s(z)|\le\frac1{6|z|},\qquad
     |z(\log\mathfrak s)'(z)|\le \frac12\qquad (\Re z>0).
 \tag{3}
\]
例如第二式的积分核是 \(K'(t)>0\)，总质量为 \(1/2\)。在正轴 \(\mathfrak s(z)\ge1\) 且递减，由 Binet 的正核直接得到。因而正轴 \(D_b(q)\le \max(1,b^{-1/2})\)，再将三个 Gamma 因子沿圆弧同时旋转，得
\[
 |D_b(q)|\le e^{3\pi/4}\max(1,b^{-1/2}) .
\]
当 \(b\ge1/2\) 时右边小于 15。若再有 \(|q|\ge1\)，由 (3) 及 \(1/b+1+1/(1+b)\le 11/3\)，得到 \(|D_b-1|\le0.85/|q|\) 及 \(|D_b|\le1.85\)。[NIST DLMF，Binet 积分](https://dlmf.nist.gov/5.9.E10_2) · [NIST DLMF，双曲余切的部分分式](https://dlmf.nist.gov/4.36.E3)

令 \(\tau=\log b\) 且 \(q=X/W_{b,m}\)，在微分时保持 \(X,r\) 不变。直接计算
\[
 0<\frac{d\log K_0(b)}{d\tau}=1+b\log\frac{b}{1+b}<1,\qquad
 |q'/q|\le 1/H.
\]
所以 (3) 给 \(|d\log D_b(q)/d\tau|\le1+3/(2H)\)。逐项微分 \(F_b\)，其第 \(j\) 项的对数导数模长至多 \(j(2+3/H)\)，从而
\[
 |F_b(q)-1|\le e^{r|q|}-1,\qquad
 |d F_b(q)/d\tau|\le(2+3/H)r|q|\, e^{r|q|}.
\]
在所有参数路径上 \(H_b\ge H>8\)、\(r\le1/(16N)\)。对 \(X\) 用 Gamma 矩母函数，
\[
 \mathbb E(e^{r|q|}-1)<0.009,\qquad
 \mathbb E(r|q|e^{r|q|})<0.0081 .
 \tag{4}
\]
确实 \(t=r/|W_{b,m}|<1/(128N)\)，两量分别为 \((1-t)^{-M}-1,\ Mt(1-t)^{-M-1}\)。因此凡 \(b\ge1/2\)，对全部正奇数 \(m\) 有
\[
              |A_m(b)|<16,\qquad |d A_m(b)/d\tau|<19 .
 \tag{5}
\]
若 \(a>2\) 而 \(b=1/a<1/2\)，不必求导，直接得 \(|A_m(1/a)|<12\sqrt a\)。

对首频 \(m=1\) 还有更紧的界。若 \(1<a\le2\)，在 \(\tau\in[-p,p]\) 上有 \(H_b\le H+2\log 2\)，进而 \(|W_{b,1}|<2.35\sqrt N\)。同一后界对任意 \(a>2,\ b=a\) 也成立。利用 Gamma 左尾的 Chernoff 界，
\(\Pr(X<|W_{b,1}|)<(0.35)^M\)。在该小事件上用全局的 15 界且 \(r|q|\le r\)，其余使用上段的 \(1.85\) 及 \(0.85/|q|\)。结合 (4) 和
\(\mathbb E(1/|q|)=|W_{b,1}|/(M-1)\)，得
\[
            |A_1(b)-1|<0.13,\qquad |dA_1(b)/d\tau|<2.4 .
 \tag{6}
\]
例如第一式的上界为 \(0.85\cdot 2.35\sqrt N/(M-1)+1.85\cdot0.009+(16+15r e^r)(0.35)^M\)。第二式可用 \(1.87(1+3/16)+0.016(2+3/8)\)。这些界亦给出了积分下微分所需的可积主控。

## 3. 吸收奇数阶的相消与其余频率

当 \(1<a\le2\)，写 \(\lambda=Mp>0\)。由于 \(H_{1/a}\ge H_a\) 且二者之差不超过 \(2p\)，
\[
  |\rho_m|\le e^{-\lambda},\qquad
  -\log\rho_m=\lambda+M(\log W_{1/a,m}-\log W_{a,m}),\qquad
  |-\log\rho_m|\le (1+2/H)\lambda .
\]
由 \(1-e^{-z}=z\int_0^1 e^{-tz}dt\) 及 \(\Re(-\log\rho_m)\ge\lambda\)，得到
\[
                |1-\rho_m|\le(1+2/H)(1-e^{-\lambda}).
 \tag{7}
\]
因此奇数阶首频的主模型 \(1-\rho_1\) 实部至少 \(1-e^{-\lambda}\)。实际振幅相对该主模型的绝对误差，用 (6) 和 (7) 至多为
\[
    \left(0.13(1+2/H)+\frac{4.8}{M}\right)(1-e^{-\lambda})
       <0.18(1-e^{-\lambda}).
\]
这里先写成 \((1-\rho_1)(A_1(a)-1)+\rho_1(A_1(a)-A_1(1/a))\)，再用 \(\lambda e^{-\lambda}\le1-e^{-\lambda}\)。高频同样由 (5) 和 (7) 得
\[
             |A_m(a)-\rho_m A_m(1/a)|<21(1-e^{-\lambda}).
\]
偶数阶无需除以这个小因子。首频主模型 \(1+\rho_1\) 的实部大于 \(0.63\)。当 \(\lambda\ge1\) 直接使用 \(|\rho_1|\le e^{-1}\)，否则用 \(|\Im\log\rho_1|\le 2\lambda/H<1/4\)。首频振幅误差小于 \(0.26\)，各高频模小于 32。对 \(a>2\)，慢支各频的绝对包络至多 \(12\cdot2^{-N}\)，直接使用快支 (5)–(6) 即可。

高频相对于快支首频的幂次权之和严格小于 \(0.00075\)。具体地，令 \(b(t)=[(H^2+\pi^2)/(H^2+\pi^2 t^2)]^{M/2}\)，则
\[
 \sum_{m\ge3,\ m\ {\rm odd}}b(m)
 \le b(3)+\frac12\int_3^\infty b(t)\,dt
 \le b(3)\left(1+\frac{H^2+9\pi^2}{12\pi^2(M/2-1)}\right).
\]
用 \(t^2-9\ge6(t-3)\) 得最后一步。在 \(H^2\le81N/16\)、\(N\ge364\) 下，括号小于 1.10，且由 \(\log(1+x)\ge x/(1+x)\) 得 \(b(3)<e^{-7.4}\)。

真实整数相位与提出的 \((H+i\pi)^{-M}\) 所差的角度至多
\[
        M\pi r/(H-r)^2<0.004 .
\]
这是由 \(0\le h_v-\log(K_0(a)r)\le r\) 及辐角的导数得到。旋转主模型时，改变的实部不超过 \(0.004|1+\epsilon\rho_1|\)。奇数阶可用 (7)，偶数阶用 2。在两种情形中，首频的实部余量严格大于所有高频与振幅误差。因而从 (2) 得真实的时间系数符号为 \((-1)^j\)，乘回原谱线的负号即为 \((-1)^{j+1}\)。

## 4. 绝对序号

取 \(L=\lfloor\sqrt N/2\rfloor\)。原证书的第 \(L\) 个点满足 \(H=N/L\le(9/4)\sqrt N\)，并已有 \(L-1\) 个较靠近零的不同实根。此后选实际相位为 \(j\pi\) 的点，依次取 \(L+1\le j\le J_N\)。其真实 \(-h_v=\pi\cot(\pi j/M)\) 至少为 \(\log(16N)\)，对应 \(H\) 不小于此量。第一个新点在旧点之后，因为在旧点 \(N/L-r>\pi\cot(\pi(L+1)/M)\)；右端可用 \(M/(L+1)\) 主控，两者约有 4 的严格差，直接由 \(L\le\sqrt N/2\) 得差大于 3。故这串新点的 \(H\) 也不超过旧点的 \(N/L\)。其符号与旧点连续交替。所有区间互不相交，共给 \(J_N-1\) 个不同负实根。这里的 \(J_N\) 随 \(N\) 以 \(N/\log N\) 增长。
