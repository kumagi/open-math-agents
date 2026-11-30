# Irrationality for slowly growing deficits

Let $f:\mathbb N\to\mathbb N$ and suppose $f(k)\le k$ for all
sufficiently large $k$. For those indices put $c_k=k-f(k)$.
If for some fixed $\alpha<1$ one has
$$
c_k\log(c_k+2)\le \alpha\log k
$$
for all sufficiently large $k$, then
$$
S=\sum_{k\ge1}\frac{k!}{(k+f(k))!}
$$
is irrational. This includes every bounded deficit, with no
monotonicity assumption on $f$. In particular it applies if
$c_k\le(1-\varepsilon)\log k/\log\log k$ eventually for some
$\varepsilon>0$. The following is a mathematical proof.
[Problem and background](https://www.erdosproblems.com/270)

## Integral scaled tails

Let $d_n=(2n)!/n!$, and write $t_k=k!/(k+f(k))!$.
Since $d_{n+1}=(4n+2)d_n$, the numbers $d_n$ form a divisibility
chain. For a late index $k\le n$, the denominator $1/t_k$ divides
$d_k$ and hence $d_n$. Every fixed positive integer $q$ divides
$d_n$ once $n\ge q$, since the product from $n+1$ through $2n$
then contains a multiple of $q$. This also absorbs any finitely
many early denominators.

The growth condition implies $c_k=o(k)$ and hence
$f(k)\ge 3k/4$ eventually, so the series converges.
If $S$ is rational, then for all sufficiently large $n$ the number
$$
U_n=d_n\left(S-\sum_{k=1}^n t_k\right)
   =d_n\sum_{j\ge1}t_{n+j}
$$
is an integer.

## A positive error after removing a polynomial

Fix $n$ large, and let $C=\max(1,c_{n+1},\ldots,c_{2n})$.
Eventually $C<n$. For $1\le j\le C$ let $c=c_{n+j}$. The factorial
identities give
$$
2^j d_n t_{n+j}
   = \frac{\prod_{d=2j-c+1}^{2j}(2n+d)}
            {\prod_{r=0}^{j-1}(2n+2r+1)}.
$$
In particular an empty numerator product has value one.
Cancel all equal factors in the numerator and denominator. Put
$y=2n+2j-c+1$. The remaining numerator is a polynomial $P(y)$
with nonnegative integer coefficients, a product of at most $C$
factors $y+b$ with $0\le b\le C$. Each remaining denominator
factor is $y-\delta$ with $0\le\delta\le2C$. Indeed every
denominator offset is at most $2j-1$, and an offset at least
$2j-c+1$ would already have cancelled.

For any polynomial $P_i$ with nonnegative integer coefficients,
division by $Y-\delta$ leaves a quotient $P_{i+1}$ with nonnegative
integer coefficients and remainder $P_i(\delta)\ge0$. For example
the divided difference of $Y^h$ is
$\sum_{r=0}^{h-1}Y^{h-1-r}\delta^r$.
Starting with $P_0=P$, divide successively by the remaining monic
factors $Y-\delta_1,\ldots,Y-\delta_l$. This gives the identity
$$
\frac{P(y)}{\prod_{i=1}^l(y-\delta_i)}
 =P_l(y)+\sum_{i=1}^l
     \frac{P_{i-1}(\delta_i)}{\prod_{r=i}^l(y-\delta_r)}.
$$
The empty denominator list gives just $P(y)$. Since $y$ is an
integer, $P_l(y)$ is an integer.

For a uniform error bound take $B=4C+2$. Every $B-\delta_i\ge1$,
so evaluation of the division identity at $B$ gives
$P_{i+1}(B)\le P_i(B)$. Nonnegative coefficients give
$0\le P_{i-1}(\delta_i)\le P(B)\le(5C+2)^C$. At the actual
argument $y$, all the denominator factors have the form $2n+d$
for a positive odd offset $d$, and are at least $2n+1$.
Thus, for each of the first $C$ terms, there is an integer $Z_{n,j}$
such that
$$
0\le 2^j d_n t_{n+j}-Z_{n,j}
   \le \frac{C(5C+2)^C}{2n+1}.
$$

## The scaled sum leaves a positive remainder below one

Consider
$$
E_n=2^C U_n-\sum_{j=1}^C2^{C-j}Z_{n,j}.
$$
If $S$ is rational this is an integer for all sufficiently large
$n$. The preceding errors are nonnegative and the remaining terms
are positive, so $E_n>0$. The first $C$ errors contribute at most
$2^C C^2(5C+2)^C/(2n+1)$.

For $C<j\le n$, put $k=n+j$. The denominator $1/t_k$ has at
least $k-C$ factors, starting at $k+1$. Its first $k-C$ factors
are each at least the corresponding factors of $d_{k-C}$,
which starts at $k-C+1$. Hence $t_k\le1/d_{k-C}$. The ratio
formula for $d_n$ now bounds the contribution from these indices by
$$
2^C\sum_{h\ge1}(4n+2)^{-h}=\frac{2^C}{4n+1}.
$$
For $j>n$, use $f(k)\ge3k/4$ and $d_n\le(2n)^n$. The last
contribution is at most
$$
2^C(2n)^n\,
\frac{(2n+1)^{-3(2n+1)/4}}{1-(2n+1)^{-3/4}}.
$$

The hypothesis gives $C\log(C+2)\le\alpha\log(2n)$ for large $n$.
If the maximum defining $C$ is one, the bound is immediate
for positive $\alpha$. If $\alpha=0$, use any positive
$\alpha<1$ instead. This bound implies $C=o(\log n)$, so
$$
\log\big(2^C C^2(5C+2)^C\big)
  = C\log(C+2)+O\big(C+\log(C+2)\big)
  \le \alpha\log n + o(\log n).
$$
All three upper bounds for $E_n$ therefore tend to zero. This
contradicts $E_n$ being a positive integer.
