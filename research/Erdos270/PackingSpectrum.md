# Different lower and upper growth exponents

For the [monotone factorial series](HausdorffSpectrum.md), fix $0\le a\le b\le1$ and prescribe
$$
 \liminf_n \frac{\log f(n)}{\log n}=a,\qquad
 \limsup_n \frac{\log f(n)}{\log n}=b .
$$
The corresponding set of values has **Hausdorff dimension $1-b$ and packing dimension $1-a$**. Both dimensions are attained within a compact family with consecutive order increments zero or one. For a single growth exponent $\alpha\ge1$, both dimensions are zero.

## Packing upper bound

The Hausdorff upper bound is the limsup covering estimate in the [preceding proof](HausdorffSpectrum.md). For packing, fix $0<c\le1$ and restrict to $f(n)\ge n^c$ at every $n\ge N$ with a fixed prefix through $N\ge4$. These values form a bounded set. At scale $\epsilon=e^{-L}$, stop at the first $n>N$ for which
$$
 f(n)\ge K_n=\left\lceil 2+\frac{L}{\log(n-1)}\right\rceil .
$$
Such an index exists. The sum from that index onward is at most $\sum_{k\ge n} k^{-K_n}\le(n-1)^{1-K_n}/(K_n-1)\le\epsilon$. One interval suffices for every completion of the prefix through $n-1$, irrespective of the size of the jump at $n$.

For $n>N+1$ the last prefix entry is less than $K_{n-1}$ and at least $(n-1)^c$. In particular $n=O_N((L+1)^{1/c}+1)$. The number of prefixes is bounded by $\binom{n-1+K_{n-1}}{K_{n-1}}$. Writing $K=K_{n-1}$, its logarithm is at most
$$
 K[(1-c)\log n+O(1)] .
$$
Uniformly at feasible large $n$, $K\log n\le [\log n/\log(n-2)]L+O(\log n)$ and $\log n=O(\log L)$. Given $\delta>0$, choose a fixed $n_0$ so that the ratio is at most $1+\delta$ and the $O(K)$ term is at most $\delta L+O(1)$ for $n\ge n_0$. The finitely many smaller indices have only polynomially many prefixes in $L$ by using the other side of the binomial coefficient. At $n=N+1$ the prefix is fixed. Summing over the polynomially many possible stopping positions gives upper box dimension at most $1-c$ after letting $\delta\downarrow0$.

The full eventual-growth condition is a countable union over prefixes and $N$. Packing dimension is bounded by the supremum of the upper box dimensions in any countable cover. Let $c$ increase to $\min(a,1)$ from below; $a=0$ uses the ambient bound. This also handles a single exponent larger than one. [Falconer, countable-cover characterization of packing dimension](https://doi.org/10.4171/JFG/96)

## An oscillating clock

For $a=b$, the regular constructions and Hausdorff lower bounds from the [preceding proof](HausdorffSpectrum.md) already give both assertions (for $a=b=1$ one may use $f(n)=n$). Suppose $a<b$. Write $t=\log q$, $u=\log\log t$ for large $q$. Set
$$
 A(t)=1/b+1/\sqrt{\log t},\qquad
 B(t)=\begin{cases}1/a+1/\sqrt{\log t},& a>0,\\
 u+1/b+2,&a=0,\end{cases}
$$
and take $D(t)=A(t)+(B(t)-A(t))(1+\sin u)/2$. Use the same independently delayed jumps, with
$$
 N_q=\left\lceil\exp(tD(t))\right\rceil,\qquad
 L_q=\left\lfloor(N_{q+1}-N_q)/2\right\rfloor .
$$
Here $1+1/\sqrt{\log t}\le D(t)=O(1+u)$ and $tD'(t)=O((1+u)/\log t)=o(1)$. Differentiating the unrounded clock and applying the mean value theorem on $[q,q+1]$ gives $L_q\sim N_q D(t)/(2q)$. Rounding is negligible since $N_q/q\to\infty$. Thus $L_q/N_q\to0$, $N_{q+1}/N_q\to1$, and $L_{q+1}/L_q\to1$. All separation and mass estimates for the regular clocks apply unchanged. As $q$ passes through the phases $\sin u=\pm1$ up to vanishing rounding errors (the phase change per integer tends to zero), $1/D(t)$ has lower and upper limits $a,b$. Rounding the continuous extremizing $q$ to the nearest integer changes $u$ by $O(1/(q t\log t))$, even after multiplication by $B-A$. The assigned orders, either $q$ or $q+1$ on this block, therefore have the prescribed lower and upper growth exponents.

With $M_q$ and $g_q$ as in the separation proof,
$$
 \log M_q=q\,t(D(t)-1)+o(qt),\qquad -\log g_{q+1}\sim qtD(t).
$$
Indeed $\log(L_i+1)=\log N_i-\log i+O(\log(2+D(\log i)))$. The derivative of $t(D(t)-1)$ has magnitude $O(1+u)$ up to $t$ beyond a fixed start. Since $\sum_{i\le q}\log(q/i)=O(q)$, replacing this function by its value at $t$ in the sum costs $O(q(1+u))=o(qt)$. The factorial-gap estimate follows from $N_q/q\to\infty$. The lower and upper limits of the log ratio are $1-b$ and $1-a$.

The lower limit gives the Hausdorff lower bound by the product mass estimate. For packing, any nonempty relatively open part of the compact coded set contains an entire cylinder. Such a cylinder has at least a fixed multiple of $M_q$ points separated by $g_q$, by choosing a continuation of each prefix. Its upper box dimension is therefore at least $1-a$. In any countable cover of the compact set, intersect with the set and take closures. Closure preserves upper box dimension; the Baire theorem gives one closure with nonempty relative interior. The countable-cover characterization of packing dimension proves the lower bound. These dimension arguments are written proofs.
