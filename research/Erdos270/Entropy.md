# A jump bound that depends on the current order

Let $S(f)=\sum_{n\ge1} n!/(n+f(n))!$, where $f$ is nondecreasing, tends to infinity, and eventually satisfies $f(n)\le n$. Write $m=f(n)$, $N=n+m$, and $\Delta_n=f(n+1)-f(n)$. If $S(f)$ is rational, then for each $\varepsilon>0$ and all sufficiently large $n$,
$$
\Delta_n\log n\le\bigl(C(f(n)/n)+\varepsilon\bigr)n,
\qquad C(x)=1+x-(1+x)\log(1+x)+x\log x .
$$
Use $0\log0=0$. Along any subsequence on which $f(n)/n\to x$, one may replace $C(f(n)/n)$ with $C(x)$. Both bounds use the prime number theorem in its ordinary Chebyshev form. The [Lean source](EntropyJump.lean) takes this analytic input explicitly and proves the finite entropy estimate, the uniform bound and the subsequence statement. [Axiom report](check-EntropyJump.log)

The [standalone Lean proof](strong-pnt/README.md) supplies this analytic input and checks the jump bound with no PNT hypothesis.

## A necessary finite inequality

The [integer obstruction](Jumps.md) supplies a lower bound for the least common multiple through $N$ in terms of $\binom{N}{m}$ and a power of $N+2$. For positive $n,m$, the terms $T_j=\binom Nj m^j n^{N-j}$ have a maximum at $j=m$. Indeed $(j+1)n T_{j+1}=(N-j)mT_j$, and the right-hand multiplier is larger up to $j=m-1$ and smaller thereafter. Summing the binomial expansion gives $(n+m)^{n+m}\le(N+1)T_m$. Taking logarithms and restoring the one missing power in the integer obstruction gives, for every sufficiently large $n$,
$$
\Delta_n\log n+N\log N-m\log m-n\log n
\le \psi(N)+\log(N+1)+\log n.
$$
This estimate holds even without the upper bound on $f$. Under the cap $m\le n$, the prime number theorem gives $\psi(N)=N+o(n)$ and the logarithmic remainder is $o(n)$. Factoring $n$ out of the entropy term gives the asserted formula. Continuity of $x\log x$ at zero covers sublinear orders as well. [Prime number theorem](https://dlmf.nist.gov/25.16)

## A concrete application

Define
$$
f(n)=\lfloor n/2\rfloor+
\sum_{1\le j,\ 2^j\le n}\left\lfloor\frac{9\,2^j}{10j}\right\rfloor.
$$
This integer function is nondecreasing. For $2^k\le n<2^{k+1}$ the added sum is $O(2^k/k)$: split at $k/2$, and bound the two parts by geometric sums. Thus $f(n)/n\to1/2$ and $f(n)\le n$ eventually. At $n=2^k-1$,
$$
\frac{\Delta_n\log n}{n}\longrightarrow \frac9{10}\log2 > C(1/2)
=\frac32+\log2-\frac32\log3.
$$
For an exact comparison, $\log3>1.09$ and $\log2<0.70$ already give $\tfrac32\log3-\tfrac1{10}\log2>\tfrac32$. The bounds follow, for example, from the logarithm series $2\sum_{i\ge0}t^{2i+1}/(2i+1)$ with $t=(x-1)/(x+1)$. Hence $S(f)$ is irrational. Here the limiting normalized jump is about 0.624 and the permitted coefficient is about 0.545. The simpler linear-in-$f$ bound yields about 0.807 at this same relative order.

For $0<x\le1$, differentiation gives $C'(x)=1-\log(1+1/x)$ and $C''(x)=1/(x(1+x))$. The minimum is $1+\log(1-e^{-1})$, about 0.541, at $x=1/(e-1)$. The explicit staircase application and this minimization are written deductions from the formal rate theorem.
