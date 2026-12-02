# One million shifts of the half-linear periodic family

For every integer $0\le c\le 1{,}000{,}000$ and every eventually periodic binary word $b$, put $f(2k)=k+c$ and $f(2k+1)=k+c+b_k$. The factorial series is transcendental and has irrationality exponent exactly two. Finite corrections of initial orders, including initial zero orders, preserve these conclusions. The verified bound here concerns the shift $c$; the period of $b$ has no bound.

## A four-function reduction at the unrotated point

Use $x_0=4/27$, $J(x)=\sum A_k x^k$, $T=\theta J$, $\theta=x\,d/dx$, and set
$$
 B_a(x)=\sum_{k\ge0}\frac{A_k}{k+a}x^k\qquad(a>0).
$$
The four basis functions are $1,J,T,B_1$. Indeed the earlier primitive satisfies $P=3xH-xB_1$, by partial fractions at $3k+2,3k+3$. Thus the basis differs by an invertible rational matrix from the [previously proved independent system](HalfLinearBase.md), invertible also at $x_0$.

Write $B_s^*=B_{s/3}$. Coefficient comparison in $(\theta^2-1/9)J-x(\theta+1/2)J=-1/9$ gives
$$
 x(a+1/2)B_{a+1}=-1/(9a)+(a+x)J-T+(1/9-a^2)B_a .
$$
The starting values are $B_2^*=6J-6T/x-2J/x+2/x$, $B_3^*=B_1$, and $B_4^*=(6/5)J-(6/5)T/x+(2/5)J/x-2/(5x)$. The first and last follow at once from $(k+2/3)(k+4/3)A_{k+1}=(k+1/2)A_k$. Therefore every $B_s^*$ for integer $s\ge2$ has an explicit four-component representation with no poles away from zero.

Let $F_c$ denote the full even/odd block generating function for the floor order, adding its $j=0$ term. Let $D_c$ denote the single-bit change generating function, with all positions included. Relative to $A_k$, their Taylor coefficients as functions of $k$ are respectively
$$
 \frac{5k+c+2}{\prod_{s=2}^{c+1}(3k+s)},\qquad
 \frac{(2k+1)(3k+c+1)}{\prod_{s=2}^{c+2}(3k+s)} .
$$
Both formulas use the normalized variable $x$ evaluated at $x_0$. If $c\ge2$ these are proper partial fractions with distinct denominators. A coefficient $v/(3k+s)$ gives $v B_s^*/3$. The shifts 0 and 1 follow by polynomial division. Subtract the rational term $1/c!$ to return to the series beginning at $j=1$.

## Why one rank test handles every period

The enlarged collection of all rotated basis functions consists of 1 and, for $0\le l<p$, the three functions $J(\zeta^l x),T(\zeta^l x),B_1(\zeta^l x)$, where $\zeta$ is a primitive $p$th root. They are independent over $\mathbb C(x)$. For the first two per mode this is the [Riccati argument](PeriodicHalfLinear.md). To include the primitives $P(\zeta^l x)$, suppose that a rational relation modulo the span of the previous functions uses a minimum positive number of primitives. Normalize one coefficient to 1 and differentiate. The previous span is closed under differentiation, and every primitive derivative belongs to it. If any normalized coefficient has nonzero derivative this gives a shorter nontrivial relation. Thus all primitive coefficients are constants. Differentiate the original relation with its now constant primitive coefficients and compare both sides. In any mode with nonzero constant, equate its $J,T$ coefficients and change variable to $\zeta^l x$. After division by the constant these are exactly the incompatible rational primitive equations from the [unrotated proof](HalfLinearBase.md). Replacing each $P$ by $B_1$ gives the claimed basis. As before, Beukers' theorem gives independence of all the values at $x_0$.

For a period-$p$ bit word with mean $h$, Fourier filtering gives mode-zero contribution $F_c(x_0)-hD_c(x_0)$, up to the rational initial correction. All other contributions belong to their own modes and the constant. Therefore it suffices for the projected rational vectors of $F_c(x_0)$ and $D_c(x_0)$ on $J,T,B_1$ to have rank two. Their difference with coefficient $h$ then has a nonzero nonconstant projection for every $h$. The associated rational Taylor-coefficient E-function property also follows from the [general increment-block construction](PeriodicIncrements.md), giving exponent two.

## Exact verification of the finite shift range

The [rational implementation](shift-rank.py) computes the three coordinates by partial fractions. For the full million-shift range, evaluate the same equations modulo the prime $998244353$. Every denominator in the calculation is invertible: the factorial indices and positive factors $2s-3$ are below the prime, and $x_0$ is a unit. A nonzero minor modulo this prime certifies a nonzero rational minor.

Let $u_s=(-1)^{s-2}B_s^*/[3(s-2)!]$ in the projected three coordinates, and define $L_d(m)=\sum_{s=2}^m s^d u_s/(m-s)!$. For $c\ge2$ evaluation of the partial-fraction numerators at $k=-s/3$ gives
$$
 F_c=(c+2)L_0(c+1)-(5/3)L_1(c+1),
$$
$$
 D_c=(c+1)L_0(c+2)-[1+2(c+1)/3]L_1(c+2)+(2/3)L_2(c+2).
$$
These convolutions are evaluated by the [standalone C++ verifier](shift-rank-ntt.cpp). It tests all three minors at every shift. The [complete run](shift-rank-ntt.log) found zero rank failures on the 1,000,001 shifts. A separate [cross-check](check-shift-rank.py) matched all modular entries against direct rational partial fractions through shift 160. It also compared the rational formulas with the original factorial sums to 100 decimal places through shift 30. [Cross-check output](shift-crosscheck.log)

Reproduce the modular certificate with `c++ -O3 -std=c++17 shift-rank-ntt.cpp -o shift-rank && ./shift-rank 1000000`. For the independent check run `./shift-rank 160 all > sample.txt` followed by `python3 check-shift-rank.py sample.txt`. The large modular computation and the functional linear independence argument are external to Lean.
