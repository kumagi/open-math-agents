# Irrationality from infrequent visits near the index

Suppose $f:\mathbb N\to\mathbb N$ is nondecreasing and $f(n)\le n$
eventually. Then
$$
S=\sum_{k\ge1}\frac{k!}{(k+f(k))!}
$$
is irrational if $n-f(n)\le C$ for infinitely many $n$, for any fixed
$C$. More generally, it is enough that
$$
(n-f(n))\log(n-f(n)+2)\le\alpha\log n
$$
at infinitely many indices, for a fixed $0<\alpha<1$. Between these indices the theorem uses monotonicity and the eventual upper bound.
[Problem statement](https://www.erdosproblems.com/270)

## Cut the sum before a near-index visit

Write $t_k=k!/(k+f(k))!$ and $d_m=(2m)!/m!$. The near-index
hypothesis gives arbitrarily large values of $f$. Monotonicity
therefore gives $f(k)\ge2$ eventually, so $S$ converges by comparison
with $1/((k+1)(k+2))$.

Assume $S$ is rational. For all sufficiently large $m$ the number
$$
U_m=d_m\left(S-\sum_{k\le m}t_k\right)
$$
is integral. Indeed $d_{m+1}=(4m+2)d_m$, and for every late $k\le m$
the denominator of $t_k$ divides $d_k$. Also any fixed positive
integer divides $d_m$ for sufficiently large $m$, because the product
from $m+1$ to $2m$ then contains a multiple of that integer. Apply
this to the denominator of $S$ and the finitely many early terms.

At a late near-index visit $n$, put $c=n-f(n)$, $J=c+1$,
$m=n-J$, and $B=2J$. For a fixed recurrent bound one may instead
take $J=C+1$ and $B=2J$ at every selected index.

## Remove the integer parts of the intervening terms

For $k=m+j$ with $1\le j<J$, if $k+f(k)\le2m$ then the
denominator of $t_k$ divides $d_m$ directly. Its factors are all
in the interval from $m+1$ to $2m$. In the remaining case
$0\le k-f(k)<2j\le B$. The numerator offsets form a consecutive interval of positive
integers ending at $2j$. All its odd offsets cancel against the
denominator offsets $1,3,\ldots,2j-1$, leaving at most $j\le J$
even factors. In the polynomial division estimate, the numerator
polynomial thus has degree at most $J$. Its value at $4B+2$ is
at most $(5B+2)^J$. The estimate supplies an integer $Z_j$ with
$$
0\le 2^j d_m t_{m+j}-Z_j
  \le \frac{B(5B+2)^J}{2m+1}.
$$
After multiplying by $2^{J-j}$, every intervening term has integer
part plus a nonnegative error. Their total error is at most
$2^J J B(5B+2)^J/(2m+1)$.

## Bound the whole remaining tail by a constant-order tail

For $k\ge n$, monotonicity gives $f(k)\ge f(n)\ge m+1$. The
constant-order sum telescopes:
$$
\sum_{k\ge n}\frac{k!}{(k+m+1)!}
 =\frac{n!}{m(n+m)!}.
$$
Consequently
$$
0<d_m\sum_{k\ge n}t_k
 \le\frac1m\prod_{h=1}^{J}\frac{m+h}{2m+h}\le\frac1m .
$$
Subtract the integer parts of the intervening terms from
$2^J U_m$. The result is a positive integer bounded above by
$$
\frac{2^J(1+J B(5B+2)^J)}{m}.
$$
For fixed $J$ this tends to zero. For variable $J=c+1$, the
logarithm of the numerator is $c\log(c+2)+O(c+\log(c+2)+1)$.
The frequent logarithmic bound forces $c=o(\log n)$ along
the selected indices. To see this, for large $c$ use the
arbitrarily large factor $\log(c+2)$ in the hypothesis, and
for bounded $c$ use $\log n\to\infty$. In particular $m/n\to1$.
The displayed upper bound tends to zero since $\alpha<1$.
This is impossible for a positive integer.

[Local polynomial division estimate](BoundedDeficits.md)
