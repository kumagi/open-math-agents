# Every eventual periodic binary half-linear order has transcendental sum

Choose a binary word $b_k\in\{0,1\}$ and define $f_b(2k)=k+2$, $f_b(2k+1)=k+2+b_k$. These orders are nondecreasing with consecutive increments zero or one. If $b$ is eventually periodic, then $S(b)=\sum_{j\ge1}j!/(j+f_b(j))!$ is transcendental and has irrationality exponent two. The period can be arbitrary.

There is a more precise linear independence statement. Fix a period $p\ge1$, put $S_0=S(0)$, and write $D_r=S_0-S(b^{(r)})$ for the order whose bits are one just when $k+1\equiv r\pmod p$. Then the $p+2$ numbers
$$
 1,\quad S_0,\quad D_0,\ldots,D_{p-1}
$$
are linearly independent over $\overline{\mathbb Q}$. Thus all algebraic linear relations among the period-$p$ values and 1 can be computed from their bit vectors. In particular the dimension of their span together with 1 is $p+2$.

## Rotations of the beta integral

Use the [half-linear differential system](HalfLinearBase.md), with $J(x)=\int_0^1\exp(x\phi(t))dt$, $\phi(t)=27t^2(1-t)/4$, $T=xJ'$, and auxiliary primitive $P$. For a primitive $p$th root of unity $\zeta$ put $J_j(x)=J(\zeta^jx)$ and $T_j(x)=T(\zeta^jx)$ for $0\le j<p$. The functions $1,(J_j,T_j)_j$ are linearly independent over $\mathbb C(x)$.

To see this, suppose there is a rational linear relation with a nonzero coefficient in mode $j$. Make the change of variable $x=\zeta^{-j}t$ and send $t\to+\infty$. The other modes and their derivatives are bounded by a polynomial in $t$ times $e^{\rho t}$ for some $0\le\rho<1$, since $0\le\phi\le1$ and $\Re(\zeta^{\ell-j})<1$ for $\ell\ne j$. This derivative bound follows directly by differentiating the integrals, including the polynomial factors in $T_\ell$. Rational coefficients and their derivatives affect only the polynomial factor. In mode $j$, $J(t)$ grows faster than $e^{\sigma t}$ for each $\sigma<1$ and $T(t)/(tJ(t))\to1$. The coefficient of $T_j$ must be nonzero; otherwise the term involving $J_j$ alone dominates the relation.

Solving for this term gives $E=T-RJ$ with $R\in\mathbb C(t)$, where $E,E'$ have the same smaller exponential bound as the other modes. In particular $R(t)/t\to1$. The differential system gives
$$
 E'=(1-R/t)E+
 \left(R+\tfrac12+\tfrac1{9t}-R'-R^2/t\right)J-\tfrac1{9t}.
$$
A nonzero rational coefficient of $J$ here would contradict the smaller exponential bound. Hence $R$ satisfies the rational Riccati equation obtained by setting that coefficient to zero.

At a pole $a\ne0$, comparison of orders gives a simple pole, and comparison of leading coefficients gives residue $a$. At 0, $R$ cannot have a pole, since $R^2/t$ would have strictly highest pole order. Its value must satisfy $R(0)^2=1/9$. At infinity the polynomial part is $t+c$. Comparing constant terms of the equation gives $c=-1/2$. In the partial fraction expansion each nonzero pole contributes $a/(t-a)$, and hence contributes $-1$ at zero. This would give $R(0)=-1/2-m$ for a nonnegative integer $m$, incompatible with $R(0)^2=1/9$. This proves the claimed independence. [Lean arithmetic check](PeriodicHalfLinear.lean)

Appending $P$ preserves independence. If $P=W+\sum_j(U_jJ_j+V_jT_j)$ with rational coefficients, differentiation and the independence just proved give, in mode zero,
$$
 U_0'+(1/2+1/(9x))V_0=2-2/(3x),\qquad V_0'+V_0+U_0/x=-2/x .
$$
These are precisely the incompatible rational equations [proved in the two-order case](HalfLinearBase.md). Every other mode contributes only to itself and the constant mode. The combined vector is an E-system over $\overline{\mathbb Q}(x)$ with all poles confined to zero. Beukers' lifting theorem transfers the full linear independence to the values at $x_0=4/27$. [Beukers, Theorem 1.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n1-p08.pdf)

## Recovering all periodic words

The change of one bit at $k$ subtracts $\tfrac32(2k+2)!/(3k+4)!$ from the zero-order series. For the coefficients $A_\ell$ of $J$ this equals $\tfrac32 A_{k+1}x_0^{k+1}$. The root-of-unity filter gives
$$
 D_r=\frac{3}{2p}\sum_{j=0}^{p-1}\zeta^{-jr}J_j(x_0)-\frac32\mathbf 1_{r=0}.
$$
The discrete Fourier matrix is invertible. Consequently the $D_r$, together with 1, span the same space as 1 and the $J_j(x_0)$. The expression for $S_0$ in the [preceding proof](HalfLinearBase.md) has nonzero $P(x_0)$ coefficient. This proves the stated $p+2$ independence. Each periodic sum is $S_0$ minus its selected $D_r$'s. Finite changes add rational constants. [Verified single-bit difference](PeriodicHalfLinear.lean) · [Kernel report](periodic-axioms.log)

Although the Fourier display uses roots of unity, the filtered series have rational Taylor coefficients: they keep precisely one residue class in the rational series $J$. Their normalized coefficient growth and common denominators inherit the bounds for $J$. They satisfy linear differential equations by the finite root-of-unity expression. Thus each periodic order sum is an irrational value at a rational point of a rational-coefficient E-function, and the irrationality exponent is two by [Fischler–Rivoal](https://arxiv.org/abs/2312.12043). A finite modification changes only the rational constant.

The Riccati argument, Fourier decomposition and application of transcendence theorems are written proofs. The signed single-bit change, obstruction at zero and preceding factorial identities have Lean checks.
