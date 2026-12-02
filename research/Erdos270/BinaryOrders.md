# Transcendental values with unit increments in Erdős 270

For every prescribed finite binary word, there are uncountably many extensions
whose factorial series is transcendental. One such extension is computable.
The orders used here have the same slope and take steps of size zero or one.
For bits $b_k$ choose
$$
f(2k)=k+2,\qquad f(2k+1)=k+2+b_k.
$$
In particular $f(n)=n/2+O(1)$ and $f(n)\le n$ for $n\ge5$.
These conclusions concern this family. Whether every monotone, divergent order
has an irrational series remains open.

## How the series distinguishes the bits

Write $P(i,m)=(i+2)\cdots(i+m+1)$ and $t(i,m)=1/P(i,m)$.
If the first differing bit is $k$, the first differing term has index
$i=2k$ and order $m=k+2$. A one replaces $t(i,m)$ by $t(i,m+1)$.
The latter is strictly smaller than $t(i,m)/2$. Every continuation on this
side has remaining tail at most $1/[mP(i+1,m)]\le t(i,m)/2$,
by comparison with a constant-order tail. Thus the two entire series are
strictly ordered, with one giving the smaller value. The map on bits is
injective even after any prescribed prefix. The algebraic numbers are countable,
so at most countably many tails give algebraic values.

## A terminating finite search

For a word of length $L\ge1$, put $n=2L-1$, let $s$ be the exact sum of
the first $n$ terms, and put $T=(L+1)P(2L-1,L+1)$. Every continuation
has its sum $S$ in $(s,s+1/T]$. For a rational polynomial
$p(X)=\sum a_iX^i$, put $M=\sum i|a_i|$. The test
$$M/T<|p(s)|$$
uses rational arithmetic and implies $p(S)\ne0$, since $0\le s,S\le1$
and $|p(x)-p(y)|\le M|x-y|$ there. If $p(S)\ne0$, all sufficiently
long prefixes pass the test since $s\to S$ and $T\to\infty$.
Every binary cylinder contains a transcendental value, hence every nonzero
polynomial can be excluded by some strictly longer extension. These statements
are checked in [PolynomialWitness.lean](PolynomialWitness.lean).

Starting at the prescribed word, enumerate primitive positive-leading integer
polynomials of positive degree by degree plus coefficient height. For each one
search the strictly longer words in breadth-first order until the test passes.
At equal lengths the implementation prefers the Thue–Morse bit at each
position. Each search terminates by the extension theorem, and each chosen
certificate remains valid in every later extension. The union is a computable
infinite word. Every nonzero rational polynomial is either constant or a scalar
multiple of an enumerated polynomial, so the series for this word is transcendental.

[Bit separation and countability](BinaryOrders.lean) ·
[Denominator extension theorem](BinaryWitness.lean) ·
[Polynomial certificates](PolynomialWitness.lean) ·
[Exact generator](transcendental-order.py) · [Lean replay](replay-binary.sh)

Run the shell replay with the configured Lean 4.33.1 Formal Conjectures checkout
as its single argument. The Python generator accepts a starting word and a finite
number of stages, for example
`python3 transcendental-order.py --prefix 111001 --stages 48`. It cross-checks
every generated enclosure by summing the defining terms independently and tests
a polynomial for which the first candidate extension fails.
