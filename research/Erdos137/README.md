# Exponent-one prime factors in short windows

For a positive integer $x$, let $d(x)$ be the product of primes
dividing $x$ exactly once. The problem asks for fixed positive integers
$h,e$ such that every sufficiently large offset $t$ has some
$t<x\le t+h$ with $d(x)^e>t$.
[Registered step](https://lefttosolve.com/p/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H2)

## Exact finite results

A failure at width $h$ means all of $t+1,\ldots,t+h$ have
$d(x)^e\le t$. The search gives the following exact counts.

| Exponent | Maximum offset | Width 2 failures | Width 3 failures | Width 4 failures |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 100,000,000 | 8,831 | 59 | 0 |
| 3 | 1,000,000,000,000 | 17,486 | 10 | 0 |
| 4 | 100,000,000,000,000 | 7,218 | 0 | 0 |
| 6 | 100,000,000,000,000 | 730 | 0 | 0 |
| 8 | 100,000,000,000,000 | 212 | 0 | 0 |

For exponent 3 the last width-3 failure in the checked range is
$t=27,558,254,931$. Its three exponent-one parts are $13,1637,1094$.
The first failure, at $t=47$, has exponent-one parts $3,1,2$.
The Lean file verifies these explicit failures. They give finite
failures at width 3 and exponent 3, with no implication for an
eventual statement.

To enumerate the low parts, factor $x=d a^2 b^3$, where $d=d(x)$
and $b$ is squarefree. Primes of even exponent at least two in
$x/d$ contribute to $a$; primes of odd exponent at least three
contribute one cube to $b$ and the remaining even exponent to $a$.
Thus the representation is unique with both $d,b$ squarefree and
$\gcd(d,ab)=1$. For an offset bounded by $T$, a potentially failing
$x$ has $d^e\le T$ and $d^e<x\le T+h$. The search generates just
those candidates, sorts them by $x$, and checks consecutive runs
against the exact offset. The independent prime-valuation sieve
reproduces all summary statistics through one million for exponents
2 and 8.

## A uniform bound with growing width

Every window of length $2p$ for prime $p$ contains two consecutive
multiples of $p$. At most one is divisible by $p^2$, so some term
has $p\mid d(x)$. Bertrand's postulate then gives $d(x)>D$ in
every window of width $4D$, for each $D\ge1$. Consequently a width of
$4(\lfloor t^{1/e}\rfloor+1)$ is enough in the registered inequality
for every $t$. The Lean theorem *Erdos137SimplePart.variable_window*
checks the exact natural-number version.

## Dyadic count of failing offsets

Fix a width $h\ge2$. An offset $t\in[X,2X]$ can fail the capped
condition $d(t+i)\le D$ for all $1\le i\le h$ only if both
$x=t+1$ and $x+1$ have exponent-one part at most $D$. Suppose
$X$ and $D$ are positive integers and $1\le B$ is a cutoff for
the squarefree cube part $b$.

First count occurrences of a term $x$ or $x+1$ with $b>B$.
For each $d\le D$, the number of possible $a$ is at most
$\sqrt{(2X+2)/(d B^3)}$. For a fixed $a$, the number of possible
$b$ is at most $((2X+2)/(d a^2))^{1/3}$. Summing first over $a$
and then $d$ gives $O(\sqrt{XD/B})$. Each such integer can affect
at most two offsets.

When both cube parts are at most $B$, the square class of
$x(x+1)$ has a squarefree representative at most $D^2B^2$.
A given class occurs at most once in this dyadic interval. Indeed,
if $x(x+1)=c r^2$ and $y(y+1)=c s^2$ with $X+1\le x<y\le2X+1$,
write $U=x(y+1)+y(x+1)$ and $V=2crs$. Then
$U^2-V^2=(y-x)^2$, with $0<V<U$. Integrality implies
$U^2-V^2\ge2U-1>x^2$, contradicting $y-x\le x$.
This is the unit-gap instance of the spacing argument in @FelixDou's
desk note #22793; the large-cube split likewise follows that note.

There are therefore $O(\sqrt{XD/B}+D^2B^2)$ failing offsets.
For $1\le D\le X^{1/3}$, choose
$B=\lfloor X^{1/5}D^{-3/5}\rfloor$ to get
$O(X^{2/5}D^{4/5})$. For fixed $e>3$ this gives
$O_e(X^{2/5+4/(5e)})$ failing offsets for the power inequality.
The count leaves the strict uniform eventual claim open.

## Reproduction

Use the Formal Conjectures checkout at
9097e2f90e66d2f6244209cb1c07f7120d17ec53 with Lean 4.33.1
and its Mathlib cache. Run Lean on *Window.lean* in that environment.

```sh
c++ -O3 -std=c++17 scan.cpp -o scan
./scan 100000000 2 8 > replay-8e2.tsv
./scan 1000000000000 3 8 > replay-12e3.tsv
./scan 100000000000000 4 8 > replay-14e4.tsv
./scan 100000000000000 6 8 > replay-14e6.tsv
./scan 100000000000000 8 8 > replay-14e8.tsv
for run in 8e2 12e3 14e4 14e6 14e8; do
  diff -u "scan-$run.tsv" "replay-$run.tsv"
done
python3 audit-small.py scan-small-e2.tsv scan-small.tsv
```
