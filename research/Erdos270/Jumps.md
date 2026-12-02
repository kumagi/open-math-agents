# A restriction on jumps of a monotone factorial-series order

Let $f$ be nondecreasing and tend to infinity, and write $S(f)=\sum_{k\ge1}k!/(k+f(k))!$. Put $m=f(n)$, $r=f(n+1)$, and $\Delta_n=r-m$. If $S(f)$ is rational, then for all sufficiently large $n$,

$$\binom{n+m}{m}(n+m+2)^{\max(\Delta_n-1,0)}\le {\rm lcm}(1,\ldots,n+m).$$

This inequality requires no upper bound on $f$. If also $f(n)\le n$ eventually, it yields the following constraint for every $\epsilon>0$ and all sufficiently large $n$:

$$\Delta_n\log n+(\log4-1)f(n)\le (1+\epsilon)n.$$

In particular, $\limsup\Delta_n\log n/n\le1$. Thus unbounded jumps of size greater than $(1+\epsilon)n/\log n$ infinitely often imply irrationality. For example, set $f(n)=\lfloor 3\,2^k/k\rfloor$ on $2^k\le n<2^{k+1}$ for $k\ge2$, and set $f(n)=1$ below 4. This nondecreasing order satisfies $f(n)=o(n)$. At $n=2^k-1$ the normalized jump tends to $3\log2/2>1$, so its series is irrational.

## Integer denominator and tail

The common denominator $D=m!\,{\rm lcm}(1,\ldots,n+m)$ clears every term through $n$. Indeed, the denominator at $j\le n$ is $f(j)!\binom{j+f(j)}{f(j)}$. Its factorial divides $m!$. Its binomial coefficient divides the least common multiple of the integers through $j+f(j)$, by the binomial valuation bound. The denominator of any fixed rational divides $D$ once $n$ is sufficiently large.

Consequently $D$ times the positive tail after $n$ is an integer at least one. Monotonicity bounds that tail by the constant-order tail of order $r\ge2$. Telescoping gives the reciprocal of $(r-1)(n+2)(n+3)\cdots(n+r)$. Hence the latter integer is at most $D$. When $r\ge m+2$, keep the first $m$ consecutive factors, which give $m!\binom{n+1+m}{m}$, and bound each of the remaining $r-m-1$ factors below by $n+m+2$. Cancel $m!$. For $r\le m+1$ the displayed binomial inequality follows directly from divisibility.

## Analytic consequence

Taking logs replaces the least common multiple by Chebyshev's $\psi(n+m)$. For $4\le m\le n$ we have $4^m\le m\binom{2m}{m}\le m\binom{n+m}{m}$. Restoring the one lost power costs at most $\log n$ when the left side is written with $\Delta_n\log n$. Thus

$$\Delta_n\log n\le\psi(n+m)-m\log4+2\log n.$$

The usual prime number theorem gives $\psi(n+m)=n+m+o(n)$ uniformly along $0\le m\le n$. This proves the coefficient-one estimate. [Prime number theorem in Chebyshev form](https://dlmf.nist.gov/25.16)

The [Lean proof](JumpBound.lean) verifies the integer obstruction, the last inequality, and the deduction from the explicitly stated PNT upper bound. It also gives an independent unconditional kernel proof with leading coefficient $\log4$: Mathlib's elementary estimate is $\psi(x)\le x\log4+2\sqrt{x}\log x$, whose secondary term is $o(n)$ for $x=n+m\le2n$. [Axiom report](check-JumpBound.log)
