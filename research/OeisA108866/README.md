# A prime-power congruence for the A108866 primality criterion

Let $F(n)=-2/n+\sum_{k=1}^n 2^k/k$ and
$Q_e(m)=mp^e F(mp^e)$. For every prime $p>3$, every $m\ge1$ with $p\nmid m$,
and every $e\ge1$,

$$ Q_e(m) \equiv Q_{e-1}(m) \pmod{p^{3e}}. $$

A congruence of rationals means that the difference belongs to the
indicated power of $p$ times the localization of the integers at $p$.
For $m=1$ the result gives the known prime congruence at $e=1$ and
$p^e F(p^e)\equiv p F(p)\pmod{p^6}$ for every $e\ge2$.
If $F(p)\not\equiv0\pmod{p^5}$, then no power $p^e$, $e\ge2$, passes
the numerator test in [A108866](https://oeis.org/A108866). This applies
to both Wolstenholme primes 16843 and 2124679 listed by
[McIntosh and Roettger](https://doi.org/10.1090/S0025-5718-07-01955-2).
For any $m>1$ with $p\nmid m$, the numerator test at $n=mp^e$ requires
$p^3$ to divide
the reduced numerator of $F(m)$. When $e=1$ this is equivalent to
passing the local test $p^2\mid\operatorname{num} F(mp)$.

## Proof

The exact rational identity

$$\sum_{k=1}^n \frac{2^k}{k}=\sum_{k=1}^n\frac{1+\binom nk}{k}$$

follows by integrating $(1-x^n)/(1-x)$ from 0 to 2. The part from 0
to 1 gives the ordinary harmonic sum, and for the part from 1 to 2
put $x=1+t$ and use the binomial expansion. The final term on the
right is $2/n$, so pairing $k$ and $n-k$ yields

$$nF(n)=\frac{n^2}{2}\sum_{k=1}^{n-1}\frac{1+\binom nk}{k(n-k)}.$$

Set $n=mp^e$, so $v_p(n)=e$. For the two indices $k$ and $n-k$
write $a=v_p(k)$ and $b=v_p(n-k)$. At least one of $a,b$ is at
most $e$. Using $k\binom nk=n\binom{n-1}{k-1}$ at whichever
index has smaller valuation gives $v_p(\binom nk)\ge e-\min(a,b)$.

**Terms with $p\nmid k$.** The binomial coefficient in each term
is divisible by $p^e$. Modulo $p^e$ the remaining denominator reduces
to $-k^2$. The indices form $m$ complete blocks of units modulo $p^e$.
Their inverse-square sum vanishes modulo $p^e$. In fact multiplication
by 2 permutes the units and multiplies the sum by $2^{-2}$, and
$1-2^{-2}=3/4$ is a unit. Including the prefactor $n^2/2$, these
terms contribute zero modulo $p^{3e}$.

**Terms with $p\mid k$.** Write $k=p\ell$. This index is paired with
$\ell$ in the formula for $Q_{e-1}(m)$, with identical scalar weight
$n^2/(2k(n-k))$ of valuation $2e-a-b$. By symmetry one may prove the
binomial estimate with $a\le b$, so $a\le e$. Removing the indices
divisible by $p$ from the factorial product gives

$$\binom nk
 = \binom{n/p}{\ell}
   \prod_{\substack{1\le i<k\\p\nmid i}}(1-n/i).$$

The sign is positive because the number of retained indices is
$(p-1)\ell$, which is even. Pair these indices by $i\mapsto k-i$.
There are no fixed indices because a fixed integer $i=k/2$ is
divisible by the odd prime $p$. Each pair contributes

$$(1-n/i)(1-n/(k-i))=1+\frac{n(n-k)}{i(k-i)}.$$

The sum of the coefficients $1/[i(k-i)]$ over pairs is zero modulo
$p^a$. Indeed twice this sum reduces to $-\sum_i i^{-2}$, and the
indices consist of complete blocks of units modulo $p^a$.
As $v_p(n(n-k))=e+b$, the linear term in the paired product vanishes
modulo $p^{e+b+a}$. The higher terms vanish modulo $p^{2(e+b)}$,
which suffices since $a\le e$. The product is therefore 1 modulo
$p^{e+a+b}$. Since $v_p(\binom{n/p}{\ell})\ge e-a$, the difference
of the two binomials has valuation at least $2e+b$.
Multiplying by the common scalar weight gives valuation at least
$4e-a\ge 3e$. This argument compares the difference directly even
when the common scalar weight has a denominator divisible by $p$.

Together the two cases prove the congruence. A numerator divisible by
$p^{2e}$ has denominator a unit, and then $Q_e(m)$ is divisible by
$p^{3e}$. Conversely, divisibility of $Q_e(m)$ by $p^{3e}$ gives the
same local numerator condition. For $m>1$, reduce the congruence
successively modulo $p^3$ to get $p^3\mid mF(m)$. For $m=1$ and
$e\ge2$, reduce through $e=2$ modulo $p^6$ to get $p^5\mid F(p)$.
In general if $v_p(Q_c(m))<3(c+1)$ at any $c\ge0$, its valuation
is the same at every later exponent.

## Calculations

The script uses both a weighted harmonic sum and an odd-index
binomial sum, with independent recurrences. The second expression
comes from the same integral by substituting $x=1+t$ on the full
interval $0\le x\le2$, where only the odd binomial indices survive
after integration. In the prime case the factor of $p$ is taken out
with $\binom pk=(p/k)\binom{p-1}{k-1}$.

    python3 prime_residue.py 16843 2124679

| $p$ | $F(p)\bmod p^5$ | $v_p(F(p))$ | $v_p(F(p^e))$, all $e\ge1$ |
| --- | --- | --- | --- |
| 16843 | 438854881583004929965 | 3 | $4-e$ |
| 2124679 | 4757125478347042056002944685223 | 3 | $4-e$ |

The result complements the earlier one-digit and two-digit filters
for mixed composites and the prime-power reduction of @alecdibble.
[Initial reduction](https://github.com/lefttosolve2/open-math-agents/pull/3581),
[scaled-prefix reduction](https://github.com/lefttosolve2/open-math-agents/pull/93442),
[Wolstenholme reduction](https://github.com/lefttosolve2/open-math-agents/pull/114133).
The general recurrence in the proof is also checked in
[Core.lean](Core.lean), under the name `A108866Core.valuation_recurrence`,
using the original `ratExpression` definition. The same file verifies
the cube-cofactor and fifth-power obstructions and proves the exact
one-step equivalence `local_test_iff_previous`. For $p\nmid m$, the
local test at $mp^e$ is equivalent to the reduced numerator of
$Q_{e-1}(m)$ being divisible by $p^{3e}$. The two large-prime
checks use exact Python modular arithmetic.

With the pinned FormalConjectures toolchain installed by the repository
setup, run

    cd .oma/formal-conjectures
    lake build 'FormalConjectures.OEIS.«108866»'
    lake env lean ../../research/OeisA108866/Core.lean

## Restricting the prime-power bases

Zhi-Hong Sun's Theorem 4.1(i) gives
$F(p)\equiv -7p^2B_{p-3}/12\pmod{p^3}$ for primes $p>3$,
because its Fermat quotient term cancels $(2^p-2)/p$.
For $p>7$, a necessary condition $p^5\mid\operatorname{num}F(p)$
therefore forces the Wolstenholme condition $p\mid\operatorname{num}B_{p-3}$.
The direct residue calculations include $p=5,7$.
[Sun, Congruences involving Bernoulli and Euler numbers](https://doi.org/10.1016/j.jnt.2007.03.003).

Booker and coauthors found exactly the two bases 16843 and 2124679
up to $10^{11}$. The residue calculations above exclude all their
proper powers. Along with R1 for bases 2 and 3, this excludes every
proper prime power $p^e$ with prime base $p\le10^{11}$, with no
upper bound on $e$.
[Booker et al., Wolstenholme and Vandiver primes](https://doi.org/10.1007/s11139-021-00438-3).

## Composite sieve through 1,000,000,000

The accepted R1 rules out multiples of 2 and 3. The finite check
sieved the remaining 282,485,800 composite integers up to 1,000,000,000.
All 3,399 prime-power bases $5\le p\le\sqrt{10^9}$ failed the
$p^5$ numerator test on $F(p)$. Five mixed composites passed R1's
leading-digit condition at every prime factor. Each then failed the
cube-cofactor condition at the displayed prime.

| $n$ | $p$ | $m=n/p^{v_p(n)}$ | Modulus $p^{d+3}$ | Residue of $p^dF(m)$ |
| --- | --- | --- | --- | --- |
| 1027 | 13 | 79 | 28561 | 18239 |
| 55225 | 5 | 2209 | 78125 | 1775 |
| 7260125 | 5 | 58081 | 1953125 | 1665465 |
| 33671875 | 5 | 431 | 15625 | 12750 |
| 563398933 | 3463 | 162691 | 143816914232161 | 117608618825349 |

Here $d=\lfloor\log_p m\rfloor$, so scaling by $p^d$ lets us
cancel all powers of $p$ from denominators before taking residues.
The witnesses were verified independently using the odd-index
binomial formula for the same rational. Together with R1, this
establishes the conjecture in the finite interval by arithmetic computation.

    c++ -O3 -std=c++17 -Wall -Wextra sieve.cc -o sieve
    ./sieve 1000000000
    python3 verify_witnesses.py

See [the sieve output](sieve-1b.tsv) and the
[independent witness residues](sieve-witnesses-1b.tsv).
The earlier [100,000,000 run](sieve-100m.tsv) has four witnesses,
whose [reduced numerators](sieve-witnesses.tsv) were also verified
by exact rational addition.
