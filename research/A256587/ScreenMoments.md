# How many first indices pass the norm screen?

For each $n$ let $W(n)$ count the distinct original indices $i\ge0$ for which the residual $m=n-2\lfloor(i+1)(i+2)/4\rfloor\ge0$ passes the binary norm test. An index counts once even when several targets or norm representations work. Define
$$
 C=\left(\frac{9L(1,\chi_{-3})}{8\pi}
 \prod_{p\equiv2\ (3),\ p>2}(1-p^{-2})^{-1}\right)^{1/2},
 \qquad K=\frac{2\sqrt2}{3}C .
$$
Then, as $X\to\infty$,
$$
 \sum_{n\le X,\ n\ {\rm even}}W(n)\sim K\frac{X^{3/2}}{\sqrt{\log X}},\qquad
 \sum_{n\le X,\ n\ {\rm odd}}W(n)\sim 3K\frac{X^{3/2}}{\sqrt{\log X}}.
$$
Within either parity, among successful pairs with $0<n\le X$ the proportion whose first contribution is at most $v n$ tends to $\sqrt v$ for $0\le v\le1$.

## Binary norm density in residue classes

For odd $N>0$, $N=u^2+3v^2$ exactly when every prime $p\equiv2\pmod3$ occurs to even order. Indeed the Eisenstein integers are Euclidean; their norms have precisely this characterization by splitting, inertness and ramification at 3. Modulo 2 their ring is the field of order four, and the units map onto its nonzero elements. An odd-norm Eisenstein integer can therefore be multiplied by a unit to become 1 modulo 2. It then belongs to $\mathbb Z[\sqrt{-3}]=\mathbb Z+2\mathbb Z[\omega]$, giving the required diagonal expression.

Let $f$ be this norm indicator on odd integers and zero on evens. Its series $F(s)$ has local factors $(1-p^{-s})^{-1}$ at 3 and at split primes, $(1-p^{-2s})^{-1}$ at odd inert primes, and 1 at 2. Thus $F(s)^2/(\zeta(s)L(s,\chi_{-3}))$ at $s=1$ is $(9/8)\prod_{p\equiv2\ (3),\ p>2}(1-p^{-2})^{-1}$. The Selberg–Delange mean-value formula gives $\sum_{N\le Y}f(N)\sim CY/\sqrt{\log Y}$. For any fixed modulus coprime to 3 the terms restricted to integers coprime to the modulus are equidistributed among its unit classes. Indeed the mean on primes for a twist by a nonprincipal character of that modulus vanishes: its values on split primes have mean zero by CRT with 3. The corresponding frobenian mean-value estimate makes this twist $o(Y/\sqrt{\log Y})$. Removing finitely many Euler factors gives the constants for the principal character. In particular each unit class modulo 8 contributes $C/4$. [Loughran and Matthiesen, Lemma 2.8, frobenian mean-value estimates](https://ems.press/content/serial-article-files/48228)

## Different target shifts rarely overlap at the leading scale

Fix two different offsets with even difference $d\ne0$. Among norm integers $N$ in any fixed odd class modulo 8, the fraction with $f(N+d)=1$ tends to zero. Take a finite set of odd inert primes avoiding $d$. For one such $p$, the fraction of norm integers with $p\nmid N$ tends to $1-p^{-2}$, by removing the local Euler factor. Conditional on being a unit they are uniformly distributed modulo $p^2$. There are $p-1$ unit classes in which $p$ divides $N+d$ exactly once. These exclude a fraction $(1-p^{-2})/p$ of the norm integers.

The exclusions at a fixed finite set of primes are independent in the limiting proportion. For any subset, impose the indicated unit classes at each prime in the subset; the missing Euler factors multiply and fixed-modulus equidistribution applies to the product modulus. Inclusion-exclusion now bounds the upper proportion of survivors by the product of $1-(1-p^{-2})/p$. Enlarging the finite set sends this bound to zero by divergence of the reciprocal primes in the class 2 modulo 3. This proves the overlap estimate without assuming an asymptotic for pairs of simultaneous norm values.

Write $R_e(Y)$ and $R_o(Y)$ for the counts of passing residuals of each parity through $Y$. For the even ones there is one affine target $4m+7\equiv7\pmod8$. For odd ones there are three distinct targets $4m+1,4m+3,4m+9$, each in one odd class modulo 8. Each single channel contributes $CY/\sqrt{\log Y}$ since its range goes to $4Y+O(1)$. The overlap estimate proves $R_e(Y)\sim CY/\sqrt{\log Y}$ and $R_o(Y)\sim3CY/\sqrt{\log Y}$.

## Summing over the first index

Write $s_i=2\lfloor(i+1)(i+2)/4\rfloor=i^2/2+O(i+1)$. A successful pair has $n=s_i+m$. On the rectangle $0\le i/\sqrt{2X},m/X\le1$, consider the product of the counting measure of the scaled indices and the counting measure of the scaled successful residuals of a fixed parity. After normalizing the factors by $\sqrt{2X}$ and $R_e(X)$ or $R_o(X)$ respectively, these converge to Lebesgue measure on the unit square: this follows first on intervals from the preceding asymptotics, then on rectangles. The condition $n\le X$ cuts out $u^2+y\le1$ up to a uniformly vanishing perturbation. Its boundary has area zero, and its area is $2/3$. This proves both constants.

For the distribution of $s_i/n$, change variables from $(u,y)$ to $(u,h=u^2+y)$. At each $0<h\le1$, the full interval in $u$ has length $\sqrt h$. The additional restriction $u^2\le vh$ retains length $\sqrt{vh}$. The ratio of the areas is $\sqrt v$.

At $X=1,048,576$ direct counting gives 128,708,116 successful even-input pairs and 299,948,436 odd-input pairs. The three odd channels separately count 386,072,878 pairs with multiplicities. These are finite counts; the ratio of the union counts converges to three asymptotically. [Independent reproducible enumeration](check-screen-moments.py) · [Exact totals](screen-moments-check.log)
