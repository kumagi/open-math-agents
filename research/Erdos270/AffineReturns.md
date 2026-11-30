# Irrationality from near returns to an affine upper bound

Let $f:\mathbb N\to\mathbb N$ be nondecreasing. Fix a positive
integer $a$ and an integer $b\le a$, and suppose $f(n)\le an+b$
eventually. Put $c_n=an+b-f(n)$ for those indices. If for some
fixed $0<\alpha<1$ there are infinitely many $n$ with
$$
c_n\log(c_n+2)\le\alpha a\log n,
$$
then $\sum_{k\ge1} k!/(k+f(k))!$ is irrational. This includes
every fixed deficit bound reached infinitely often. The
proof below permits arbitrary gaps between those indices.
[The slope-one case](RecurringDeficits.md)

For $b<0$, replacing the upper line by $an$ increases each
deficit by the fixed constant $-b$. Along the selected indices
this changes $c\log(c+2)$ by $o(\log n)$, by the mean-value
theorem and $c=O(\log n)$. Absorb that change by increasing
$\alpha$ to a constant still below one. It suffices to use
$0\le b\le a$.

## A scaled tail at a cutoff before a return

Write $g=a+1$, $D_m=(gm+b)!/m!$ and $t_k=k!/(k+f(k))!$.
The $D_m$ form a divisibility chain, since
$$
D_{m+1}/D_m
 =g\prod_{\substack{b+1\le\ell\le b+g\\\ell\ne g}}(gm+\ell).
$$
The eventual upper bound on $f(k)$ implies the denominator
of $t_k$ divides $D_k$ for large $k$. Each fixed positive
integer divides $D_m$ eventually, since $D_m$ contains at least
$m$ consecutive factors starting at $m+1$. The selected
indices force $f$ to become arbitrarily large. Its monotonicity
then gives convergence by comparison with
$1/((k+1)(k+2))$. If the sum $S$ were rational, therefore,
$$
U_m=D_m\left(S-\sum_{k=1}^m t_k\right)
$$
would be an integer for all sufficiently large $m$.

At a large selected index $n$, take
$J=\lceil(c_n+1)/a\rceil$ and $m=n-J$. This ensures
$f(n)\ge am+b+1$. For $k=m+j$ with $1\le j<J$,
if $k+f(k)\le gm+b$, all the factors in the denominator
of $t_k$ occur in $D_m$.

## Integer approximation for the intervening terms

In the remaining case let $c=g(m+j)+b-(m+j+f(m+j))$.
Then $c<gj$, and the factorial identity is
$$
g^jD_m t_{m+j}
 =\frac{\prod_{d=gj+b-c+1}^{gj+b}(gm+d)}
        {\displaystyle\prod_{\substack{b+1\le d\le b+gj\\g\nmid d}}(gm+d)}.
$$
The numerator offsets are contained in $[b+1,b+gj]$.
Every offset not divisible by $g$ cancels. At most $j$
multiples of $g$ remain in the numerator. Relative to
$y=gm+gj+b-c+1$, all remaining numerator factors have the
form $Y+\beta$, and all remaining divisor factors have
the form $Y-\delta$, with $0\le\beta,\delta\le gJ$.
The resulting numerator polynomial $P$ has degree at most $J$.

For each division by $Y-\delta$, the constant remainder
is the value of the current polynomial at $\delta$.
Its coefficients and those of the quotient are nonnegative
integers. At $B=2gJ+2$ the quotient's value is at most
the current polynomial's value. Hence every remainder
is at most $P(B)\le(3gJ+2)^J$. There are at most $aJ$
divisions and all the divisor factors at $y$ are at
least $gm+b+1$. For some integer $Z_j$,
$$
0\le g^jD_m t_{m+j}-Z_j
  \le \frac{aJ(3gJ+2)^J}{gm+b+1}.
$$
The same estimate holds in the integral case with zero
error. Multiplying by $g^{J-j}$ bounds the total error
of the intervening terms by $g^J aJ^2(3gJ+2)^J/m$.

## The rest of the tail and the contradiction

For $k\ge n$, monotonicity gives $f(k)\ge am+b+1$.
Comparison with the telescoping constant-order tail yields
$$
0<D_m\sum_{k\ge n}t_k
 \le \frac1{am+b}\prod_{h=1}^{J}\frac{m+h}{gm+b+h}
 \le \frac1{am+b}.
$$
Subtracting the integer parts of the intervening terms
from $g^J U_m$ leaves a positive integer bounded above by
$$
\frac{g^J(1+aJ^2(3gJ+2)^J)}{m}.
$$
The logarithm of the numerator is
$J\log(J+2)+O_{a,b}(J+1)$, which is
$c_n\log(c_n+2)/a+O_{a,b}(c_n+\log(c_n+2)+1)$.
Along the selected indices $c_n=o(\log n)$, and $m/n\to1$.
The displayed bound tends to zero since $\alpha<1$, giving
the contradiction.
