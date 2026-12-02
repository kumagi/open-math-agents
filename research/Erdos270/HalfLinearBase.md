# Transcendence for the floor and ceiling half-linear orders

For $j\ge1$ take $f_-(j)=\lfloor j/2\rfloor+2$ and $f_+(j)=\lceil j/2\rceil+2$. Write $S_\pm=\sum_{j\ge1} j!/(j+f_\pm(j))!$. Then $1,S_-,S_+$ are linearly independent over the algebraic numbers. In particular, both series are transcendental. Every nonzero rational linear combination of the two series has irrationality exponent exactly 2. Changing finitely many terms of either order changes its sum by a rational number and preserves all these conclusions. The monotone problem for a general order remains open. [Erdős problem 270](https://www.erdosproblems.com/270)

## Expressing both series in one regular differential system

Use $x_0=4/27$, $\theta=x\,d/dx$ and
$$
 A_k=(27/4)^k(2k)!/(3k+1)!,\quad
 J(x)=\sum_{k\ge0}A_k x^k,\quad
 T=\theta J,\quad H(x)=\sum_{k\ge0}\frac{A_k}{3k+2}x^k,\quad
 P(x)=\int_0^x H(s)\,ds.
$$
The recurrence $(k+2/3)(k+4/3)A_{k+1}=(k+1/2)A_k$ gives
$$
 J'=T/x,\qquad T'=T+(1/2+1/(9x))J-1/(9x).
$$
The constant term in the second equation comes from $J(0)=1$. The same recurrence gives
$$
 \frac{A_k}{3k+2}=2\big[A_k-(k+4/3)A_{k+1}\big],\qquad
 P'=H=\left(2-\frac{2}{3x}\right)J-\frac{2}{x}T+\frac{2}{3x}.
$$
Thus $1,J,T,P$ satisfy a homogeneous linear differential system with rational coefficients and no finite poles away from zero.

These are E-functions. For $J$ the normalized coefficient is
$k! A_k=(27/4)^k/[\binom{3k}{k}(3k+1)]$. Its absolute value is exponentially bounded, and through index $N$ a common denominator divides $4^N\operatorname{lcm}(1,\ldots,3N+1)^2$, using $\binom{3k}{k}\mid\operatorname{lcm}(1,\ldots,3k)$. Chebyshev's bound makes this exponential in $N+1$. The coefficients are rational. The system supplies differential finiteness. Multiplication of normalized coefficients by $k$ for $T$, or division by $3k+2$ for $H$, preserves these bounds (one extra lcm for $H$). Integration shifts the normalized coefficient sequence of $H$ by one position to give that of $P$. [Coefficient identities](HalfLinearBase.lean) · [Binomial and lcm verification](EFunctionBase.lean)

Adding the $j=0$ term temporarily, the $2k,2k+1$ pair for $S_-$ contributes $(5k+4)(2k)!/(3k+3)!$. Consequently
$$
 S_-+\tfrac12=\tfrac53 H(x_0)-\frac{P(x_0)}{3x_0}.
$$
Switching to the ceiling order changes only the odd terms. The difference in the $k$th pair is $\frac32(2k+2)!/(3k+4)!$, so
$$
 S_- - S_+=\tfrac32\big(J(x_0)-1\big).
$$

## Functional linear independence

First $1,J,T$ are independent over $\mathbb C(x)$. The beta integral gives
$$
 J(x)=\int_0^1 e^{x\phi(t)}\,dt,\qquad \phi(t)=\tfrac{27}{4}t^2(1-t).
$$
Indeed $\int_0^1 t^{2k}(1-t)^kdt=(2k)!k!/(3k+1)!$. The maximum of $\phi$ is one at $2/3$. As $x\to+\infty$, $J$ grows faster than every polynomial and $T/(xJ)\to1$. For the latter claim the probability measures proportional to $e^{x\phi}dt$ concentrate on $\phi>1-\delta$ for every $\delta>0$, by comparison with a positive-length interval on which $\phi>1-\delta/2$.

On the negative ray, $J(-s)\asymp s^{-1/2}$ for $s\to+\infty$. On $[0,1/2]$, $\phi$ is bounded above and below by positive multiples of $t^2$; on $[1/2,1]$ it is comparable to $1-t$. Also $|T(-s)|\ll J(-s/2)\ll s^{-1/2}$, by $u e^{-u}\ll e^{-u/2}$ for $u\ge0$. If $T=R J+B$ for rational functions $R,B$, the positive ray forces $R(x)/x\to1$. The negative ray then forces $|B(-s)|\asymp s^{1/2}$, impossible for a rational function, whose nonzero leading growth at infinity has integer exponent. The growth on the positive ray also rules out rational $J$.

Suppose next that $P=U J+V T+W$ with rational functions $U,V,W$. Differentiation and independence of $1,J,T$ give
$$
 U'+(1/2+1/(9x))V=2-2/(3x),\qquad V'+V+U/x=-2/x .
$$
Neither $U$ nor $V$ can have a pole at a nonzero point, since the derivative of the vector at a pole would have a strictly higher order than the right side of its first-order system. At zero, a pole of maximum order $m\ge1$ would make $-m$ an eigenvalue of the residue matrix $\left(\begin{smallmatrix}0&-1/9\\-1&0\end{smallmatrix}\right)$ by comparison of the coefficient of $x^{-m-1}$. Its eigenvalues are $\pm1/3$. Thus $U,V$ must be polynomials.

Eliminate $U=-2-x(V'+V)$. In the remaining equation
$$
 -xV''-(1+x)V'-(1/2)V+V/(9x)=2-2/(3x),
$$
a $V$ of degree $d\ge1$ with leading coefficient $b_d$ gives the nonzero coefficient $-(d+1/2)b_d$ in degree $d$. A constant $V$ would be $-4$ from the constant coefficient and $-6$ from the residue at zero. This contradiction proves the independence of all four functions. The [coefficient check in Lean](HalfLinearBase.lean) alternatively shows that the rational primitive's Taylor coefficients cannot terminate.

## Specialization

Beukers' refinement of Siegel–Shidlovskii lifts any homogeneous algebraic relation at a nonzero ordinary algebraic point of an E-system to a functional relation of the same degree. For these four linearly independent functions, this excludes every linear relation among their values at $x_0$. The expression for $S_-$ has nonzero coefficient of $P(x_0)$; the difference $S_- - S_+$ has nonzero coefficient of $J(x_0)$ and no $P(x_0)$ term. It follows that $1,S_-,S_+$ are linearly independent over $\overline{\mathbb Q}$. [Beukers, Theorem 1.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n1-p08.pdf)

Both series are values at the rational point $x_0$ of E-functions with rational Taylor coefficients; $P(x)/x$ has a removable zero-denominator singularity at zero and normalized coefficients $k! [x^k]H/(k+1)$. Rational linear combinations preserve this class. The irrationality-exponent conclusion follows from Fischler–Rivoal. [Fischler–Rivoal](https://arxiv.org/abs/2312.12043)

The coefficient recurrence, pair decompositions and polynomial obstruction were checked in Lean. The integral estimates, rational-pole argument and application of the two transcendence theorems are written proofs. [Kernel report](half-linear-axioms.log)
