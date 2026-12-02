# Exact size and limiting shape of the surviving prefix intervals

For the monotone factorial series write $T(n,h)=n!/(n+h)!$. Fix a minimum order $a\ge2$. After reading $n$ terms, retain the convex interval of all possible tails consistent with each nondecreasing prefix starting at order at least $a$. The total Lebesgue length $L_{n,a}$ satisfies
$$
 L_{n,a}\sim C_a n^{1-a},\qquad C_a=\int_0^1 x^{a-2}e^x\,dx .
$$
In particular $L_{n,2}\sim(e-1)/n$. There is also an explicit limiting probability law for the location of the surviving points. These are finite-prefix statements, compatible with [Crmarić–Kovač's measure-zero theorem](https://arxiv.org/abs/2504.18712) and the [full Hausdorff dimension of the limiting attainable set](HausdorffSpectrum.md).

## Disjoint intervals and exact total length

The maximum tail with order at least $h$ from index $k$ is
$$
 W(k,h)=\sum_{i\ge k}T(i,h)=k!/[(h-1)(k+h-1)!].
$$
The constant continuation attains this bound, and divergent continuations approach it by delaying the next rise. The infimum zero can be approached by an immediate large rise. At a first differing index $k$, the branch taking order $r$ contributes at least $T(k,r)$, whereas all continuations taking order at least $r+1$ together as possible values are bounded above by $W(k,r+1)=T(k,r)/r$. For $r\ge2$ this leaves a positive gap. Thus distinct prefix hulls are disjoint. This is also the familiar rational-prefix decoding separation.

A prefix ending at $h=a+j$ has hull length $W(n+1,a+j)$. There are $\binom{n+j-1}{j}$ such prefixes, by recording the first index at which each of the thresholds $a+1,\ldots,a+j$ is reached. These are arbitrary weakly increasing $j$ indices from 1 through $n$, including simultaneous rises. Accordingly its contribution to the total is
$$
 \binom{n+j-1}{j}W(n+1,a+j)=
 \frac{n(n+1)}{j!(a+j-1)\prod_{i=0}^{a}(n+j+i)}.
$$
Summing gives an exact positive series. For each $j$, the factor $n(n+1)/\prod(n+j+i)$ times $n^{a-1}$ tends to one. Uniformly in $j$ the factor is at most $1/\prod_{i=2}^{a}(n+i)$. Dominated convergence gives the asymptotic and the finite bound
$$
 L_{n,a}\le \frac{C_a}{(n+2)\cdots(n+a)},\qquad
 C_a=\sum_{j\ge0}\frac{1}{j!(a+j-1)} .
$$
Termwise integration of $x^{a-2}e^x$ gives the displayed integral. Thus the rate and constant follow from prefix counting alone.

## Terminal height and scaled distance to the constant plateau

Choose $X_n$ according to normalized Lebesgue length on the prefix hulls. Let $J_n$ be the amount by which the last prefix order exceeds $a$. The same exact sum and domination prove convergence in total variation to
$$
 p_j=\frac1{C_a j!(a+j-1)},\qquad j=0,1,\ldots .
$$
Conditional on $J_n=j$, the encoded weakly increasing tuple of threshold indices is uniform. For fixed $j\ge1$, its minimum $K_n$ divided by $n$ converges to the minimum $Y_j$ of $j$ independent uniform variables on $[0,1]$. For example the probability of all threshold indices exceeding $k$ is the ratio $\binom{n-k+j-1}{j}/\binom{n+j-1}{j}$, which tends to $(1-y)^j$ for $k/n\to y$.

Let $P=W(1,a)$ be the constant-plateau endpoint and $Z_n=n^{a-1}(P-X_n)$. Conditional on $j=0$ this converges to the uniform distribution on $[0,1/(a-1)]$, because the entire terminal tail ranges over an interval of length $W(n+1,a)$. Conditional on $j\ge1$, the plateau agrees with the prefix up to $K_n-1$; subsequently the value remaining from $K_n$ lies between zero and $W(K_n,a+1)$. The same bound holds for any point in its convex hull. Consequently
$$
 W(K_n,a)-W(K_n,a+1)\le P-X_n\le W(K_n,a).
$$
Away from $K_n/n=0$, scaling the outer terms gives the same limit $Y_j^{1-a}/(a-1)$. The limiting minimum has no atom at zero, so this proves convergence in distribution. Combining the conditional limits with the total-variation limit of the weights gives the mixture: with probability $p_0$ take the uniform law above, and with probability $p_j$ take $Y_j^{1-a}/(a-1)$.

For $a=2$, $p_j=1/[(e-1)(j+1)!]$. The limiting distribution function is zero for negative $z$, equals $z/(e-1)$ on $[0,1]$, and for $z>1$ equals
$$
 \frac{\exp(1-1/z)-1}{(e-1)(1-1/z)} .
$$
In particular the normalized unscaled cover measures converge weakly to the single rational endpoint $P$, even though the surviving divergent orders have full Hausdorff dimension.

The finite-hull factorial cancellation and plateau difference are [kernel-checked](PrefixCover.lean). [Axiom report](prefix-cover-axioms.log) An [independent exact enumeration](check-prefix-cover.py) checks disjointness and masses for each finite sample. [Output](prefix-cover-check.log) The [adaptive cover](TubeEntropy.md) gives a sharp fixed-resolution neighborhood law.
