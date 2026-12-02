# The scalar Chebyshev error in the Goldbach progression reduction

For every even integer $n>50000$, let $D=\lfloor\sqrt{\lfloor n/\lfloor n^{1/4}\rfloor\rfloor}\rfloor$, let $\vartheta(n)$ be the sum of $\log p$ over all primes $p\le n$, and put

$$W(n)=\sum_{2\le d\le D,\ (d,n)=1}\frac{|\mu(d)|\log d}{\varphi(d)}.$$

Then $24|\vartheta(n)-n|W(n)\le n$. This discharges the scalar recentering estimate in the stated reduction by a published explicit prime number theorem, an elementary divisor estimate and a reproducible finite calculation. The [Lean file](Reduction.lean) checks the implication from these three inputs. Their separate verification status is described below. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/174324)

## Odd inverse totients

For $t\ge1$, the sum of $1/\varphi(d)$ over odd $d\le t$ is at most $\tfrac32(1+\tfrac12\log t)$. Indeed, Euler's product gives

$$\frac d{\varphi(d)}=\prod_{p\mid d}\left(1+\frac1{p-1}\right)
=\sum_{r\mid d,\ r\text{ squarefree}}\frac1{\varphi(r)}.$$

Writing $d=rk$ in the sum, both factors are odd. The inner sum of $1/k$ is at most $1+\tfrac12\log t$, by bounding each term $1/(2j+1)$ for $j\ge1$ by the integral of $1/(2x+1)$ over $[j-1,j]$. The remaining sum of $1/(r\varphi(r))$ over squarefree odd $r\le t$ is bounded by the finite product of $1+1/(p(p-1))$ over odd primes $p\le t$.

Enlarge that product to all odd integers $2j+1\le t$, $j\ge1$. Each factor is at most

$$\frac{1+1/(2j)}{1+1/(2j+2)}=1+\frac1{j(2j+3)},$$

since $2j(2j+1)\ge j(2j+3)$. The product telescopes to at most $3/2$, including the empty product. This proves the inverse-totient estimate for every positive integer $t$. The [Lean proof](OddTotients.lean) alternatively inserts the odd primes one at a time in the harmonic sum and telescopes the same factor bound. Its [axiom report](odd-axioms.txt) was produced with the pinned toolchain.

## Analytic tail

For $n>5{,}000{,}000$, write $L=\log n$. Theorem 1, Table 15, row $X_0=X_1=5\cdot10^6$, column $k=2$, gives $|\vartheta(n)-n|\le0.15952n/L^2\le(4/25)n/L^2$. [Broadbent, Kadiri, Lumley, Ng and Wilk](https://arxiv.org/pdf/2002.11068#page=32)

Every modulus coprime to the even integer $n$ is odd. We have $D\le\sqrt n$, $|\mu(d)|\le1$, and $\log d\le L/2$. The inverse-totient estimate gives $W(n)\le (L/2)(3/2)(1+L/4)\le L^2/4$ for $L\ge12$. The product is therefore at most $n/25$, which is stronger than required.

## Finite interval

Both checkers replace the coprimality test by oddness and retain the squarefree test. This produces a pointwise upper bound for $W(n)$. They rely on integer arithmetic, including the exact integer square roots in $D$. A separate twelve-term rational atanh series with a geometric tail verifies the endpoints for $\log 2$.

* [Pointwise verification](check-finite.py) encloses each prime logarithm using the bit length of $p^{256}$ and outward bounds for $\log 2$. It computes each small totient by counting coprime residues. The largest certified upper bound for the normalized error over all 2,475,000 even arguments is below 0.739, at 69,990. [Exact output](finite.txt)
* [Interval verification](check-blocks.py) independently generates primes on odd indices, sieves totients and Möbius values and encloses each interval's prime product using its 64th power. On an interval $[a,b]$ it bounds the absolute error by the larger of $b-\vartheta(a-1)$ and $\vartheta(b)-a$, and uses $D\le\lfloor\sqrt{\lfloor b/\lfloor a^{1/4}\rfloor\rfloor}\rfloor$. Its 11,317 intervals each give a normalized upper bound below 0.756. [Exact output](blocks.txt)

Reproduce the checks with Python 3 and its standard library:

    python3 check-log-two.py
    python3 check-finite.py
    python3 check-blocks.py

The Lean implication uses the standard axioms allowed by the project. The two finite replays run separately from Lean. The PNT input is a published analytic theorem and the odd inverse-totient input is independently proved in Lean above. The parent reduction has an additional, independent prime-progression variation hypothesis.
