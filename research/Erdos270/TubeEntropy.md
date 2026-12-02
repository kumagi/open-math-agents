# Sharp small-neighborhood length of the monotone value set

For fixed $a\ge2$, let $K_a$ be the closure of the values of divergent nondecreasing orders taking values at least $a$. Write $(K_a)_\epsilon$ for its open $\epsilon$-neighborhood on the line and $X=\log(1/\epsilon)$. Then
$$
 -\log |(K_a)_\epsilon|
 \sim \sqrt{2(a-1)\,X\log X}\qquad(\epsilon\downarrow0).
$$
Here $|\cdot|$ is Lebesgue length. This determines the first sublinear term in the logarithm of the covering number: $\log N_\epsilon(K_a)=X-(\sqrt{2(a-1)}+o(1))\sqrt{X\log X}$. In dimension one, covering by intervals of length $\epsilon$ and taking neighborhood length divided by $\epsilon$ agree within constant factors, by packing and a maximal separated set.

## Upper bound by stopping at a height-dependent index

As in the [prefix calculation](PrefixCoverLaw.md), $T(n,h)=n!/(n+h)!$ and $W(n,h)=n!/[(h-1)(n+h-1)!]$ is the maximum remaining sum from $n$ at order at least $h$. Put $H=\lfloor X^{2/3}\rfloor$ and $N_h=\lceil e^{X/h}\rceil$ for $a\le h\le H$. Stop at the first index $n$ for which $f(n)>H$ or $n\ge N_{f(n)}$. A stop always occurs by $N_a$. Take $f(0)=a$ when discussing the first step.

* If $n\ge N_{f(n-1)}$, the previous step was safe and therefore $n=N_h$ for $h=f(n-1)$. For each previous prefix with height at most $h$ take an interval of length $W(n,h)$. This covers every completion under this stop condition.
* Otherwise let $h$ be the largest height in $[a,H]$ with $n<N_h$. Then $f(n-1)\le h$ and the stop requires $f(n)\ge h+1$. For each previous prefix of height at most $h$, use a single interval of length $W(n,h+1)$. For $h<H$ these indices lie in $N_{h+1}\le n<N_h$; for $h=H$ they lie in $1\le n<N_H$.

In both cases the number of previous prefixes is at most $\binom{n-1+h-a}{h-a}$. The covers are finite, so their closed intervals cover the closure as well. Enlarge each by $\epsilon$ on either side. Since $N_H\gg H^2$, when $n\ge N_H$ or more generally $n\ge H^2$, the count is at most $e\,n^{h-a}/(h-a)!$ by bounding the extra factors by $(1+h/n)^{h-a}$. Also $N_h^h\le 2e^X$ uniformly for all sufficiently large $X$, due to $h/N_h\to0$ uniformly.

The horizontal stop at $N_h$ contributes at most $O_a(N_h^{1-a}/(h-a)!)$, using $W(n,h)\le n^{1-h}/(h-1)$. For a vertical range at $h<H$, the contribution is bounded by
$$
 \frac{O_a(1)}{(h-a)!}
 \left(\sum_{n\ge N_{h+1}}n^{-a}+\epsilon N_h^{h-a+1}\right)
 \ll_a \frac{e^{-(a-1)X/(h+1)}}{(h-a)!}.
$$
This uses $W(n,h+1)\le n^{-h}/h$. At the top height $H$, the segment $H^2\le n<N_H$ contributes $O_a(1/(H-a)!)$ by the same sum starting at $H^2$. For $n<H^2$ the exact hull contribution per index is
$$
 \binom{n-1+H-a}{H-a}W(n,H+1)
 =\frac{n}{H(H-a)!\prod_{i=0}^a(n+H-i)} .
$$ It is at most $1/[nH(H-a)!]$ for $a\ge2$ and $H\ge a$. The enlargement overhead on these small indices is $\exp(-X+O(H\log H))$ by the crude binomial bound $(2H^2)^H$.

The upper bound is therefore a polynomial-in-$X$ factor times the largest of $e^{-(a-1)X/(h+1)}/(h-a)!$ for $a\le h<H$, and negligible top-height terms. Set $h=t\sqrt{X/\log X}$. On any fixed compact subinterval of $t>0$, Stirling's formula gives the logarithmic cost divided by $\sqrt{X\log X}$ as $(a-1)/t+t/2+o(1)$ uniformly. Smaller $t$ are bounded below by the first term and larger $t$ by factorial growth; take the compact interval sufficiently wide. The minimum is $\sqrt{2(a-1)}$. The top factorial cost is of order $X^{2/3}\log X$ and the polynomial counting factor contributes only $O(\log X)$.

## Matching separated families

Choose $j$ to be an integer asymptotic to $\sqrt{2(a-1)X/\log X}$ and $N=\lfloor e^{X/(a+j-1)}/4\rfloor$. Start at height $a$ and make $j$ unit rises at arbitrary distinct indices in $[N,2N)$, with any fixed divergent continuation beyond $2N$. Two distinct choices first differ at some $n<2N$, with the smaller height $r\le a+j-1$. The monotone first-difference gap is at least
$$
 T(n,r)-W(n,r+1)\ge \tfrac12 T(n,r)\ge \tfrac12(2N+a+j)^{-(a+j-1)}>2\epsilon
$$
for all sufficiently large $X$. Indeed $2N+a+j\le(3/4)e^{X/(a+j-1)}$ eventually. The $\epsilon$-neighborhood thus has length at least $2\epsilon\binom{N}{j}$. Taking logs, using $\binom Nj\ge(N/j)^j$, the negative logarithm is at most
$$
 (a-1)X/(a+j-1)+j\log j+O(j).
$$
The selected $j$ gives precisely the matching leading constant.

## Gauge and rational-count consequences

For every fixed $\gamma>0$, the full set of monotone divergent sums has zero Hausdorff measure for the gauge
$$
 h_\gamma(r)=r\exp\!\left(\gamma\sqrt{\log(1/r)\log\log(1/r)}\right)
$$
at sufficiently small $r$. Choose $a$ so large that $\sqrt{2(a-1)}>\gamma$. The uniform cover estimate makes the $h_\gamma$ cost tend to zero for $K_a$. Any divergent monotone order eventually reaches $a$; replacing its preceding terms by constant order $a$ changes the value by a rational number and puts it in $K_a$. Countable stability of Hausdorff null sets proves the claim.

Reduced rationals of denominator at most $Q$ have spacing at least $Q^{-2}$. Applying the tube estimate at $\epsilon=1/(3Q^2)$ gives
$$
 \#\{x\in K_a:x\in\mathbb Q,\ {\rm den}(x)\le Q\}
 \le Q^2\exp\!\left[-(2\sqrt{a-1}+o(1))\sqrt{\log Q\log\log Q}\right].
$$
This bound includes the rational endpoints supplied by bounded or terminating orders in the closure. It does not decide whether a divergent order represents a rational. The stopping cover and the entropy asymptotics are written proofs.
