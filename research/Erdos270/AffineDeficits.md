# Variable deficits below affine orders

Let $a$ be a positive integer and $b$ an integer with $b\le a$.
Suppose $f(k)\le ak+b$ for all sufficiently large $k$, and put
$c_k=ak+b-f(k)$ for those indices. If there is a fixed
$0<\alpha<1$ such that
$$
c_k\log(c_k+2)\le\alpha\log k
$$
eventually, then $\sum_{k\ge1}k!/(k+f(k))!$ is irrational.
No monotonicity of $f$ is needed. This proves the same
variable-deficit criterion at every positive integral slope.
[The slope-one argument](BoundedDeficits.md) ·
[Problem and background](https://www.erdosproblems.com/270)

For $b<0$ replace the upper affine function by $ak$. This
increases the deficit by the fixed constant $-b$. For fixed
$d\ge0$, the mean-value theorem gives
$$
(c+d)\log(c+d+2)-c\log(c+2)
 \le d\bigl(1+\log(c+d+2)\bigr).
$$
The hypothesis implies $c_k=O(\log k)$, so the increase is
$o(\log k)$ and can be absorbed by taking a slightly larger
$\alpha<1$. It suffices to consider $0\le b\le a$.

Write $g=a+1$ and let $D_n=(gn+b)!/n!$. The product formula yields
$$
\frac{D_{n+1}}{D_n}
 =g\prod_{\substack{b+1\le\ell\le b+g\\\ell\ne g}}(gn+\ell).
$$
Indeed the factor with $\ell=g$ cancels $n+1$ and leaves $g$.
Thus the $D_n$ form a divisibility chain. Since each contains
at least $n$ consecutive positive factors starting at $n+1$,
every fixed positive integer divides all sufficiently large $D_n$.
For late $k\le n$ the term denominator
$(k+f(k))!/k!$ divides $D_k$. If the sum were rational,
the scaled tail $U_n=D_n\sum_{j\ge1}(n+j)!/(n+j+f(n+j))!$
would therefore be integral for all sufficiently large $n$.

Let $C=\max(1,c_{n+1},\ldots,c_{2n})$. Take $1\le j\le C$
and write $c=c_{n+j}$. Denote the $k$th series term by $t_k$.
Cancelling factorials gives
$$
g^j D_n t_{n+j} =
\frac{\prod_{d=gj+b-c+1}^{gj+b}(gn+d)}
     {\displaystyle\prod_{r=0}^{j-1}
       \prod_{\substack{b+1\le\ell\le b+g\\\ell\ne g}}
         (gn+gr+\ell)}.
$$
The denominator offsets $gr+\ell$ are distinct and lie in
$[1,gj+b]$. After cancelling common factors and substituting
$y=gn+gj+b-c+1$, the numerator polynomial $P(y)$ is a product
of factors $y+\beta$ with $0\le\beta\le C$. Every surviving
denominator factor is $y-\delta$ with $0\le\delta\le gC+b$.
Thus the monic divisions from the slope-one proof give an
integer polynomial value and a nonnegative remainder.

With $B=2(gC+b)+2$, each division reduces the value of the
quotient at $B$. The nonnegative constant remainder from
each division is therefore at most $P(B)\le(B+C)^C$. There
are at most $aC$ divisions, and each nonempty remaining
denominator product is at least $gn+1$. It follows that for
some integer $Z_{n,j}$,
$$
0\le g^jD_n t_{n+j}-Z_{n,j}\le\frac{aC(B+C)^C}{gn+1}.
$$
Subtract $\sum_{j=1}^C g^{C-j}Z_{n,j}$ from $g^C U_n$. The
result is positive. Its first $C$ errors contribute at
most $g^C aC^2(B+C)^C/(gn+1)$.

For $C<j\le n$, the order $f(n+j)$ is at least
$a(n+j-C)+b$. Comparing the factors with those of
$D_{n+j-C}$ gives $t_{n+j}\le 1/D_{n+j-C}$. The ratio
formula bounds the contribution of these terms by
$g^C\sum_{h\ge1}(gn+1)^{-h}=g^C/(gn)$.
For $j>n$ the original order satisfies $f(k)\ge 3ak/4$
for all sufficiently large $k=n+j$. This gives convergence
and bounds the last part of the scaled tail by
$$
g^C(gn+b)^{an+b}
\frac{(2n+1)^{-3a(2n+1)/4}}{1-(2n+1)^{-3a/4}}.
$$

As before, $C\log(C+2)\le\alpha\log(2n)$ and
$C=o(\log n)$. With $a,b$ fixed, the logarithm of
$g^C aC^2(B+C)^C$ is $C\log(C+2)+O_{a,b}(C+\log(C+2))$.
Thus the first error bound tends to zero. The same holds
for the two tail bounds, the last with exponential decay
in $n\log n$. For large $n$ this gives a positive integer
strictly less than one if the sum is rational.
