# Almost-everywhere and residual behavior of the self-power sine

For real $\alpha$, define
$$a_n(\alpha)=n\sin(\pi\alpha n^n),\qquad
d_n(\alpha)=\lfloor \alpha n^{n+1}\rfloor\bmod n.$$
The original question takes $\alpha=1/(2\pi)$.
The following argument establishes the behavior for a full-measure
set of parameters and for a dense $G_\delta$ set.
[Registered question and digit reduction](https://lefttosolve.com/p/mse-5100758.R1.H1)
· [General shrinking-target results by Vicente Saavedra-Araya](https://academic.oup.com/imrn/article/2026/17/rnag194/8771579)

## Counting interval hits for almost every parameter

Put $u_n=n^n$. Let each $I_n\subset[0,1)$ be a union of at most two
disjoint intervals with total length $\delta_n$ and put
$E_n=\{\alpha\in[0,1) : \{u_n\alpha\}\in I_n\}$.
Endpoints have measure zero. Since $u_n$ is an integer, the measure
of $E_n$ is $\delta_n$. On any interval $J$, every full period of
length $1/u_n$ contributes the fraction $\delta_n$ of its length.
At most two partial periods remain, and their total error is at
most $2\delta_n/u_n$. In particular,
$$
\big|\lambda(E_m\cap E_n)-\delta_m\delta_n\big|
\le 4\delta_n\,u_m/u_n \qquad (2\le m<n),
$$
by applying the period bound to the at most $2u_m$ intervals
forming $E_m$.

For $m\ge2$, $u_{m+1}/u_m=(m+1)(1+1/m)^m\ge m+1$. Therefore
$\sum_{2\le m<n}u_m\le2u_{n-1}$ and
$\sum_{2\le m<n}u_m/u_n\le2/n$.
For $X_N=\sum_{n=2}^N\mathbf 1_{E_n}$ and
$A_N=\sum_{n=2}^N\delta_n$, the covariance estimate gives
$\operatorname{Var}X_N\le A_N+16\sum_{n=2}^N\delta_n/n\le9A_N$.
If $A_N\to\infty$, take the first $N_j$ for which $A_{N_j}\ge j^2$.
The overshoot is at most one. Chebyshev's inequality and the first
Borel–Cantelli lemma give $X_{N_j}/A_{N_j}\to1$ almost surely,
using the countable tolerances $1/r$. Monotonicity of both counts
and $A_{N_{j+1}}/A_{N_j}\to1$ give $X_N/A_N\to1$ through all $N$.
Integer translation extends the conclusion to almost every real
parameter.

For $I_n=[1/3,2/3]$, this gives a set of indices of density $1/3$
on which $|a_n(\alpha)|\ge(\sqrt3/2)n$. For a fixed $c>0$, take
$I_n=[0,c/n)\cup(1-c/n,1)$ for $n>2c$. The number of hits through
$N$ is asymptotic to $2c\log N$, and on each hit
$|a_n(\alpha)|<\pi c$. Intersecting the full-measure sets for
$c=1/r$ gives
$$
\limsup_{n\to\infty}|a_n(\alpha)|=\infty,qquad
\liminf_{n\to\infty}|a_n(\alpha)|=0
$$
for almost every $\alpha$.

## A dense $G_\delta$ set

For each $N$, the union over $n\ge N$ of the inverse images of
$(1/3,2/3)$ under $\{u_n\alpha\}$ is open and dense. The same
holds for the union over $n\ge N$ of the sets
$\{\alpha : \|u_n\alpha\|<1/(rn)\}$, for each positive integer
$r$. Indeed, each set contains an interval or a point in every
full period of its associated grid, and the grid mesh
$1/u_n$ tends to zero. The Baire category theorem gives the
same two limit statements on a dense $G_\delta$ set.

The measure and category conclusions leave the behavior at
$\alpha=1/(2\pi)$ open.

For rational $\alpha=a/b$ with $b>0$, every multiple of $b$ gives
$a_n(\alpha)=0$. When $\alpha$ is nonintegral, the progression
$n\equiv1\pmod b$ has constant nonzero absolute sine
$|\sin(\pi a/b)|$, since $n^n\equiv1\pmod b$. Thus the two limit
statements hold for every nonintegral rational parameter as well.
At integer parameters the sequence vanishes identically.

## Dense sets of exceptional parameters

There are uncountably many parameters in every open interval for
which $|a_n(\alpha)|\le\pi$ eventually. At level $n$ use the closed
intervals
$$[k/u_n,(k+1/n)/u_n],\qquad k\in\mathbb Z.$$
The next grid is spaced by $1/u_{n+1}$. Because
$u_{n+1}/u_n\ge2(n+1)$, the length of each parent interval
in units of the next spacing is at least $2+2/n$.
The child length in these units is $1/(n+1)$. Thus at
least two disjoint children fit inside each parent. The nested
intervals along distinct infinite binary choices have distinct
limits, and every limit satisfies $n\|u_n\alpha\|\le1$ at every
level of the construction. A first interval fits inside any
given open interval once the mesh is small enough.

Similarly, use $[(k+1/3)/u_n,(k+2/3)/u_n]$ at every level from
$n\ge4$. A parent spans at least $2(n+1)/3$ next-grid spacings,
while a child spans one third of a spacing. Each parent again
contains two disjoint children. The resulting uncountable set
in any interval has $|a_n(\alpha)|\ge(\sqrt3/2)n$ eventually.
