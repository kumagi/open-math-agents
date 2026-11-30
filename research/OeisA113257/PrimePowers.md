# Uniform distribution modulo every positive integer

Write
$$
a(n)=\sum_{i=1}^n i^{2(n-i+1)^2},\qquad
L_r=p^r(p-1),\qquad
C_p=\#\{1\le u\le p-1:(p-1)\mid 2u^2\}.
$$
The prime shift in [Left to Solve note #38886](https://lefttosolve.com/p/OeisA113257.conjecture1)
extends to all prime powers. For a prime $p$, $r\ge1$, and $n\ge r$,
$$
a(n+L_r)\equiv a(n)-p^{r-1}C_p\pmod{p^r}.
\tag{1}
$$
This implies the residues of A113257 are eventually periodic and exactly
uniform modulo every positive integer. [Sequence definition](https://oeis.org/A113257)

## Prime-power shift

Reindexing by the distance from the end gives
$a(n)=\sum_{\ell=1}^n(n-\ell+1)^{2\ell^2}$.
The first $n$ summands of $a(n+L_r)$ have the same exponents and bases
congruent to the corresponding summands of $a(n)$ modulo $p^r$. Thus the
difference is congruent to the tail
$$
S_r(n)=\sum_{j=0}^{L_r-1}(L_r-j)^{2(n+j+1)^2}.
$$
For $r=1$, group the indices according to $j\bmod(p-1)$.
In each group the bases range over the whole prime field, while the
positive exponents are constant modulo $p-1$. The field power sum is
$-1$ if the exponent is divisible by $p-1$ and $0$ otherwise.
The shifted index $n+j+1$ traverses each residue modulo $p-1$ once
across the groups, giving $S_1(n)\equiv-C_p\pmod p$.

For $r\ge2$ put $q=L_{r-1}=\varphi(p^r)$ and group
$j=u+tq$ with $0\le u<q$ and $0\le t<p$. For fixed $u$, write
$c=L_r-u$ and $E=2(n+u+1)^2$. The exponents in the group agree
with $E$ modulo $q$. Euler's theorem therefore permits replacing
each exponent by $E$ on the unit bases. On nonunit bases both powers
vanish modulo $p^r$ because their exponents are at least $r$.
Since $q^2$ is divisible by $p^r$, the binomial theorem gives
$$
(c-tq)^E\equiv c^E-Etq c^{E-1}\pmod{p^r}.
$$
In the sum over $t$, the linear correction is divisible by $p^r$.
Indeed $E$ is even, and $2\sum_{t=0}^{p-1}t=p(p-1)$.
Thus the group contributes $p c^E$ modulo $p^r$.
The bases $c=L_r-u$ and $q-u$ are congruent modulo $p^{r-1}$,
so replacing $c$ by $q-u$ in $p c^E$ preserves the result.
Summing over $u$ shows $S_r(n)\equiv pS_{r-1}(n)\pmod{p^r}$.
Iterating down to $r=1$ proves (1).

## Uniform phases

Here $1\le C_p\le p-1$. For every positive integer $b$ coprime
to $p$, every $n\ge r$, and every residue $v\bmod p^r$, there is
exactly one $0\le j<p^r$ such that
$$
a(n+j b L_1)\equiv v\pmod{p^r}.
$$
For $r=1$, (1) gives the nonzero slope $-bC_p$.
For $r\ge2$, the induction hypothesis determines $j_0=j\bmod p^{r-1}$.
Writing $j=j_0+t p^{r-1}$ with $0\le t<p$, successive $t$ change the
value by $-b p^{r-1}C_p$ modulo $p^r$ by (1), because
$p^{r-1}L_1=L_r$. The $p$ lifts are therefore all distinct.
Applying (1) $p$ times also gives the period $p^{r+1}(p-1)$ for
$a(n)$ modulo $p^r$ starting at $n=r$.

## Combining primes

Let $d=\prod_{p\mid d}p^{r_p}>1$ and $M=\max_{p\mid d} r_p$.
Every residue modulo $d$ occurs exactly $\prod_{p\mid d}p(p-1)$
times in each complete interval of length
$$
T_d=\prod_{p\mid d}p^{r_p+1}(p-1)
$$
beginning at any index at least $M$. This count also holds for a tuple
of prescribed residues with an arbitrary nonnegative index offset
for each prime power.

To prove the count, add the primes in increasing order and let $P$
be the product period for the primes already handled. All prime
divisors of $P$ are smaller than the new prime $p$. Break the new
period into $p^{r_p}$ phases with step $P p(p-1)$, taking each base
index once in the first phase. The earlier constraints are unchanged
through the phases, and exactly one phase satisfies the new residue
condition by the uniform-phase result. The first phase contains
$p(p-1)$ complete earlier periods. Induction gives the claimed
count, and the Chinese remainder theorem converts a residue modulo
$d$ into its tuple of prime-power residues.

In particular, writing $A_{d,v}(N)=\#\{0\le n<N:a(n)\equiv v\bmod d\}$,
the complete-period count gives
$$
\left|A_{d,v}(N)-\frac{N}{d}\right|
 \le M+\prod_{p\mid d}p(p-1)
 \le M+\operatorname{rad}(d)^2.
$$
The initial $M$ indices contribute at most $M$ to the discrepancy.
In the last incomplete period, both the expected count and the actual
count are between zero and the complete-period count. The case $d=1$
is exact with no remainder.
