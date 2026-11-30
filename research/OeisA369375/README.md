# Finite prime coverings for A369375

Let $D(n,m)=|2^{2^n-1}-1-2^m|$. The merged reduction leaves the
multipliers $m=2^n k-1$ with $k\ge2$. Its even case assumes
$n>5$, $n$ even, and $k\not\equiv0\pmod3$.
[OEIS A369375](https://oeis.org/A369375) · [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/74030)

## Lean result

Write $T=2^n$. For every $n>0$ and prime $p$, if $p-1$ divides $k-1$
and $k\ge1$, then
$$D(n,Tk-1)\equiv1\pmod p.$$
For odd $p$, Fermat's little theorem gives $2^{T(k-1)}\equiv1\pmod p$.
The gap is $2^{Tk-1}+1-2^{T-1}$, so the two powers cancel modulo $p$.
For $p=2$ the gap is odd.

Given any bound $B$, take any positive multiple of $(B+3)!$ for $k-1$.
Then $k\equiv1\pmod3$ and $D(n,Tk-1)\equiv1\pmod p$ for every prime
$p\le B$. Thus finite prime-divisor coverings cannot settle the
even step. At every fixed $n>0$, prime divisors of residual gaps
occur above every bound. The three claims are checked in
`NoFiniteCover.lean`. The compositeness conjecture remains open.

## Finite sieve

For each prime $p>2$, put $b=2^{2^n}\pmod p$. The divisibility
condition is $b^k\equiv b-2\pmod p$. When there is a solution, the
solutions form one residue class modulo the multiplicative order
of $b$. The sieve computes that class and marks its multipliers.
An independent Python checker verifies every marked prime divisor
directly against the gap. For each tested $n$, all factors in the
sieve are smaller than the gap.

| $n$ | Range of $k$ | Prime bound | Gaps with a divisor | Unresolved by the sieve |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 2–65,000 | 200,000 | 54,664 | 10,335 |
| 8 | 2–65,000 | 200,000 | 54,104 | 10,895 |
| 10 | 2–65,000 | 200,000 | 57,709 | 7,290 |
| 12 | 2–65,000 | 200,000 | 53,154 | 11,845 |

The sieve covers all multipliers in these finite ranges, including
classes excluded by the original reduction. Each output row gives a
witness or marks a multiplier for further checking.

## Irreducibility of the gap polynomial

For $k\ge2$ and $0\le r\le n$, the polynomial
$$F_{k,r}(X)=X^{2^r k}-X^{2^r}+2$$
evaluates to twice $D(n,2^n k-1)$ at $X=2^{2^{n-r}}$. Lean checks
this identity and proves that $F_{k,r}$ is irreducible over $\mathbb Q$.
In fact, $X^a-X^b+2$ is irreducible over $\mathbb Q$ whenever
$a>b>0$ and $b\mid a$. This is a special case of the published
trinomial criterion of Koley and Reddy.
[An irreducibility criterion for polynomials over integers, Theorem 10](https://arxiv.org/abs/1907.03307)

The proof in `Trinomial.lean` shows that a root of norm at most one
would have $z^b=1$ by taking real parts, which contradicts the
trinomial equation because $b\mid a$. For a monic integer polynomial
with prime absolute constant term, roots outside the closed unit disk
force irreducibility. In a nontrivial factorization both absolute
constant terms would exceed one. Gauss's lemma transfers the result
to $\mathbb Q$. The compositeness of the specialized integer gaps
remains open.

## Modular exclusions with a fixed multiplier class

For even $n\ge6$, write $r=(n-6)/2$. If $k\equiv4\pmod{6615}$,
the following five rules give proper prime divisors. Lean checks
the period of $2^{2^{6+2r}}$ under repeated fourth powers modulo each
prime, the exponent reduction in $k$, and each divisibility rule.

| Prime divisor | Condition on $r$ |
| ---: | --- |
| 41 | $r\equiv1\pmod2$ |
| 127 | $r\equiv2\pmod3$ |
| 181 | $r\equiv4\pmod6$ |
| 1,471 | $r\equiv30\pmod{42}$ |
| 15,121 | $r\equiv0\pmod{18}$ |

A prime gap in this multiplier class would require
$n\equiv18$ or $30\pmod{36}$ and $r\not\equiv30\pmod{42}$.
These conditions leave 12 of the 126 even index classes modulo 252,
including when $k=4$ itself. The Lean kernel also checks the list of
remaining classes.

## Exact composite checks in the initial ranges

For the terms left by the sieve in the following four ranges, GMP
computes the full base-two Fermat remainder. Each remainder differs
from one. The output in `fermat-*.tsv` records the full remainder
reduced modulo 1,000,000,007 and 1,000,000,009.

| $n$ | Range of $k$ | Proper-divisor witnesses | Base-two Fermat witnesses |
| ---: | ---: | ---: | ---: |
| 6 | 2–1,200 | 1004 | 195 |
| 8 | 2–300 | 241 | 58 |
| 10 | 2–90 | 76 | 13 |
| 12 | 2–24 | 19 | 4 |

## Reproduction

From the pinned Formal Conjectures checkout, with the project
statement and reduction modules available, run the Lean check.

```sh
lake build OMAReductions.R_oeis_a369375_R1
lake env lean /absolute/path/to/research/OeisA369375/NoFiniteCover.lean
lake env lean /absolute/path/to/research/OeisA369375/Trinomial.lean
```

Run the sieve and verify the rows independently.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror sieve.cpp -o sieve
for n in 6 8 10 12; do
  ./sieve "$n" 65000 200000 > "sieve-$n.tsv"
done
python3 verify-sieve.py sieve-6.tsv sieve-8.tsv sieve-10.tsv sieve-12.tsv
```

Pass the sieve output to the full modular exponentiation checker.

```sh
c++ -O3 -std=c++17 check-sieved.cpp -lgmpxx -lgmp -o check-sieved
./check-sieved 6 1200 < sieve-6.tsv
./check-sieved 8 300 < sieve-8.tsv
./check-sieved 10 90 < sieve-10.tsv
./check-sieved 12 24 < sieve-12.tsv
```
