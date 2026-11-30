# Upper bounds for prime-valued indices of A113257

Write $P(N)$ for the number of indices $n<N$ for which $a(n)$ is prime.
The sequence is the power sum defined in the repository. For a finite set
of primes $S$, the common period used below is
$T(S)=\prod_{p\in S}p^2(p-1)$. Both counts follow from the affine-shift
argument of @Cortexyn, Left to Solve note #38886.

## Formal bounds

The Lean theorem `primeCount_le_of_cutoff` bounds $P(N)$ by
$M+1+(N+64^M)/\log(M+1)$ for every integer $M\ge 1$. The period for
primes up to $M$ is at most $\operatorname{primorial}(M)^3\le64^M$.
The finite Euler product for the reciprocal sum over smooth numbers
gives
$\prod_{p\le M}(1-1/p)\le 1/H_M\le 1/\log(M+1)$.
Full periods give the main term, and the remaining incomplete period
contributes at most one full period's survivors.

Taking $M=\lfloor\log_{64}N\rfloor$ gives
$P(N)\le M+1+2N/\log(M+1)$ for $N\ge64$. The theorem
`primeCount_le_loglog` gives $P(N)\le6N/\log\log N$ for $N\ge64^5$.
`primeCount_isBigO_loglog` checks the corresponding asymptotic statement.

For a squarefree positive integer $d$, let $A_d(N)$ count the indices
$n<N$ with $d\mid a(n)$. The theorem `squarefree_divisor_count_remainder`
proves
$$
\left|A_d(N)-\frac{N}{d}\right|\le d^2.
$$
Over a full period for the primes dividing $d$, the count is exactly
$\prod_{p\mid d}p(p-1)$. Any remainder of the period contributes between
zero and this full count, which is at most $d^2$.

## Selberg deduction

The deduction uses the remainder estimate and a finite weight argument.
In Lean, `sieveQuadratic_eq_totient_sum` diagonalizes the main term,
`primeCount_le_of_selbergMass` verifies the explicit weight choice, and
`harmonic_le_selbergMass` gives the lower bound on the normalizing sum.
The resulting finite inequality is `primeCount_le_selbergLevel`.

For an integer $z\ge1$, let $S(N,z)$ count the indices surviving the primes
at most $z$. Put $Q=\prod_{p\le z} p$ and let $\mathcal D$ consist of the
squarefree integers at most $z$. Every member of $\mathcal D$ divides $Q$.
Define
$$
G=\sum_{r\in\mathcal D}\frac1{\varphi(r)},\qquad
u_r=\begin{cases}\mu(r)/(\varphi(r)G)&r\in\mathcal D,\\0&\text{otherwise},\end{cases}
\qquad
\lambda_d=d\sum_{\substack{r\mid Q\\d\mid r}}\mu(r/d)u_r
\quad(d\mid Q).
$$
The weights satisfy $\lambda_1=1$, vanish for $d>z$ and have
$|\lambda_d|\le d$. The first two statements follow from the support
and $\mu(r)^2=1$ on $\mathcal D$. For the bound, the total of the
absolute values $|u_r|$ is one. Möbius inversion on the divisors of $Q$
gives $u_r=\sum_{r\mid d\mid Q}\lambda_d/d$.

The square of $\sum_{d\mid a(n),\ d\mid Q}\lambda_d$ equals one at
every survivor and is nonnegative elsewhere. Expanding the square and
applying the remainder estimate at $[d,e]$ gives
$$
S(N,z)\le
N\sum_{d,e\mid Q}\frac{\lambda_d\lambda_e}{[d,e]}
+\sum_{d,e\in\mathcal D}|\lambda_d\lambda_e|[d,e]^2.
$$
There are at most $z^2$ summands in the error, and each is at most
$z^6$. For the main term, write $1/[d,e]=(d,e)/(de)$ and use
$(d,e)=\sum_{r\mid(d,e)}\varphi(r)$. The quadratic form is therefore
$\sum_{r\mid Q}\varphi(r)u_r^2=1/G$.

Finally $G\ge H_z$. Group the summands of $H_z=\sum_{m\le z}1/m$ by
their squarefree radical. For each squarefree $r$, the sum of $1/m$ over
all positive integers with radical $r$ is $1/\varphi(r)$, by multiplying
the geometric prime-power series. The truncated groups cover only
$r\le z$, so their sum is at most $G$.

Since $a(n)\ge n$ for $n\ge1$, prime values excluded by the sieve occur
only at indices $n\le z$. It follows that
$$
P(N)\le z+1+\frac{N}{\log(z+1)}+z^8.
$$
Choose $z=\lfloor N^{1/10}\rfloor$ for $N\ge2$. Then
$\log(z+1)\ge(\log N)/10$ and $z+1+z^8\le3N^{4/5}$.
The inequality $\log N\le5N^{1/5}$ bounds the error by $15N/\log N$,
giving $P(N)\le25N/\log N$. The theorems `primeCount_le_log` and
`primeCount_isBigO_log` check the explicit and asymptotic forms.

The finite optimization uses the usual Selberg square and quadratic-form
diagonalization. [Koukoulopoulos, The Distribution of Prime Numbers, Chapter 21](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

## Unit-bounded Selberg weights

The optimized weights in fact satisfy $|\lambda_d|\le 1$. For fixed
positive $d$, map each pair $(r,e)$ with $r\in\mathcal D$, $d\mid r$,
and $e\mid d$ to $x=(r/d)(d/e)$. Then $xe=r$ and
$\gcd(x,d)=d/e$, so $x$ determines both inputs. Also $x\in\mathcal D$.
Because $r$ is squarefree, $\varphi(r)=\varphi(x)\varphi(e)$.
Summing over this injection and using $\sum_{e\mid d}\varphi(e)=d$ gives
$$
G\ge d\sum_{\substack{r\in\mathcal D\\ d\mid r}}\frac1{\varphi(r)}.
$$
The triangle inequality now gives $|\lambda_d|\le1$.

The remainder sum is thus at most $z^6$. The Lean theorem
`primeCount_le_selbergLevel_sharp` gives
$$
P(N)\le z+1+\frac{N}{\log(z+1)}+z^6.
$$
For $N\ge2$ and positive $t$, the cutoff $z=\lfloor N^t\rfloor$
gives $P(N)\le (1/t)N/\log N+3N^{6t}$ in
`primeCount_le_of_power_cutoff`. The choice $t=1/8$ and
$\log N\le4N^{1/4}$ give the universal constant 20 in
`primeCount_le_twenty_log`.

For every $\varepsilon>0$, take $t=1/(6+\varepsilon/2)$.
The error $3N^{6t}$ is $o(N/\log N)$ because $6t<1$.
The Lean theorem `primeCount_eventually_le_six_add` proves that
$P(N)\le (6+\varepsilon)N/\log N$ for all sufficiently large $N$.

## Squared second moment

Using $[d,e]\le de$ in each summand gives the tighter error bound
$\bigl(\sum_{d\in\mathcal D}d^2\bigr)^2$ in
`primeCount_le_selbergLevel_moment`.
For integers $z\ge2$, $\sum_{d\le z}d^2\le(2/3)z^3$.
With $z=\lfloor N^{1/7}\rfloor$ and $\log N>9$, the two errors
are at most $(3/2)N^{1/7}$ and $(4/9)N^{6/7}$.
The inequality $\log x\le x^s/(s e)$ for $x>1$ and $s>0$ follows
from $\log(s\log x)\le s\log x-1$. It bounds the two errors by
$(21/32)N/\log N$ and $(7/6)N/\log N$ respectively, using $e\ge8/3$.
The main term is at most $7N/\log N$. For $\log N\le9$, use
$P(N)\le N$. This proves $P(N)\le9N/\log N$ for every $N\ge2$ in
`primeCount_le_nine_log`.

## Uniform constant seven

The shorter periods for the primes through 5 and through 13 give convenient
finite-sieve estimates for small and moderate $N$. When $T$ is any common
period, its survivor fraction agrees with that of the product period. This
follows by counting the same product of the two periods in either order.
At most one full period's survivors contribute to the incomplete period.

| Primes | Common period | Survivor fraction | Upper bound for $P(N)$ |
| --- | ---: | ---: | --- |
| 2, 3, 5 | 900 | $4/15$ | $(4/15)N+246$ |
| 2, 3, 5, 7, 11, 13 | 901800900 | $192/1001$ | $(192/1001)N+172972814$ |

Write $L=\log N$. The trivial bound $P(N)\le N$ applies for $L\le7$.
For $7<L\le12$, $12<L\le24$, and $24<L\le34$, use the relevant
bound above with $N\ge900$, $N\ge100000$, or $N\ge16000000000$,
respectively. These follow from $e\ge8/3$.

For $L\ge34$ set $z=\lfloor N^{3/20}\rfloor$. Then $z\ge4$ and
$\sum_{d\le z}d^2\le z^3/2$. The squared error is at most $N^{9/10}/4$.
The main term contributes at most $(20/3)N/L$, and the small-prime
exception contributes at most $(3/2)N^{3/20}$. For $s>0$ and $sT\ge1$,
the inequality $1+s(L-T)\le e^{s(L-T)}$ gives
$Le^{-sL}\le Te^{-sT}$ for $L\ge T$.
With $T=34$, $e^{34/10}\ge28$ and $e^{34(17/20)}\ge5100$, the two
error terms contribute at most $(17/56+1/100)N/L$. Thus the coefficient
is bounded by $20/3+17/56+1/100<7$.
The Lean theorem is primeCount_le_seven_log.

## Uniform bounds on translated intervals

Let $P(m,N)$ count prime terms at indices $m\le n<m+N$.
The full-period distribution for shifted residue tests gives the
same complete-period count for every choice of offsets and targets.
The incomplete period contributes a discrepancy of at most
$\prod_{p\in S}p(p-1)$ from its expected count $N/\prod_{p\in S}p$.
This is the Lean theorem `shifted_count_remainder`.

Give every prime the same offset $m$ and target zero to extend the
squarefree $d^2$ remainder bound to the interval. The Selberg weight
calculation is unchanged because its main term depends only on the interval
length. A prime term divisible by a sieve prime at most $z$ can occur
only at index at most $z$. This gives
$$
P(m,N)\le (z+1-m)_+ + \frac{N}{\log(z+1)}
+\left(\sum_{d\in\mathcal D}d^2\right)^2
$$
in `primeIntervalCount_le_selbergLevel_moment`, where $(u)_+=\max(u,0)$.
In particular, for every $\varepsilon>0$ there is an $N_0$ such that
$P(m,N)\le(6+\varepsilon)N/\log N$ for every $N\ge N_0$ and every
$m$. The uniform quantifier over $m$ is inside the eventual statement
in `primeIntervalCount_eventually_le_six_add`.
[Axiom report](axioms-intervals.log)
