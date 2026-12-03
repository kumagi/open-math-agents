# How small or large can the odd median be?

Let $V=\{\lfloor(i+1)(i+2)/4\rfloor:i\ge0\}$. For $r+s+t=n$ with $r,s,t\in V$, $r\le s\le t$ and $s$ odd, let $L(n)$ be the smallest possible $s$, and $D(n)$ the smallest possible $n/2-s$. Give both quantities the value $+\infty$ if the set is empty. These statistics count each input once even when many representations attain the same endpoint.

For $X<n\le2X$ the proportion with $L(n)\le h(X)$ tends to zero whenever $h=o(\sqrt{X\log X})$. The proportion with $D(n)\le h(X)$ tends to zero whenever $h=o(X^{2/3})$. For every $\epsilon>0$ and all sufficiently large $n$, the pointwise bounds are
$$
 L(n)\ll_\epsilon n^{1-1/175+\epsilon},\qquad
 D(n)\ll_\epsilon n^{1-2/525+\epsilon}.
$$
The two chosen representations can differ. Both endpoints are attained along infinite subsequences in their sharpest possible form. One has $L(t+1)=1$ for every $t\in V$ with $t\ge1$, and $D(2s)=0$ for every odd $s\in V$.

## Exact counts near the endpoints

Write $V(y)=\#(V\cap[0,y])$, $O(y)=\#\{s\in V:s\le y,\ s\text{ odd}\}$ and
$$
 B_h=\{r+s:r,s\in V,\ r\le s\le h,\ s\text{ odd}\}.
$$
Since each value is $\lfloor u^2/16\rfloor$ for a unique odd $u\ge3$, one has $V(y)=2\sqrt y+O(1)$ and $O(y)=\sqrt y+O(1)$ for $y\ge1$. In fact $u\bmod16$ belongs to $\{5,7,9,11\}$ for odd floors. The gap to the next value after $v$ is $\sqrt v+O(1)$, by taking the difference of the two consecutive squares.

For any fixed $\eta>0$, uniformly for integers $1\le h\le(1/2-\eta)\sqrt X$ and $X$ sufficiently large, the number of inputs in $(X,2X]$ with $L(n)\le h$ equals
$$
 \sum_{b\in B_h}[V(2X-b)-V(X-b)]
  = |B_h|\,[2(\sqrt2-1)\sqrt X+O(1)].
$$
Indeed $n=t+b$, $0\le b\le 2h$, forces $t>X-2h>h$. Consecutive candidate values of $t$ differ by at least $\sqrt{X-2h}-O(1)>2h$. Thus each input has a unique $(t,b)$ even when $b$ admits several decompositions. The square roots in each bracket shift by $O(h/\sqrt X)$.

For $1\le h\le(1/(2\sqrt2)-\eta)\sqrt X$, the number with $D(n)\le h$ equals
$$
 \sum_{\substack{r\in V\\r\le2h}}[O((2X-r)/2)-O((X-r)/2)]
 =V(2h)\,[(1-1/\sqrt2)\sqrt X+O(1)].
$$
Here $r+(t-s)\le2h$ and $s\ge X/2-h$. The first gap above $s$ exceeds $2h$, forcing $t=s$. Conversely $2s+r$ has the required representation when it falls in this interval. The intervals $[2s,2s+2h]$ for candidate $s$ are disjoint. These identities also explain the different powers of $h$ for the two endpoints.

## How many bottom-pair sums occur?

For $h\ge2$, $|B_h|\asymp h/\sqrt{\log h}$. For the upper bound, $b\in B_h$ implies that at least one of $16b+2,16b+10,16b+18$ is a sum of two squares. The count of norms through $Y$ is $O(Y/\sqrt{\log Y})$, and the odd norms alone give $\gg Y/\sqrt{\log Y}$. One can apply the frobenian multiplicative mean-value theorem to the indicator of odd norms. Its Euler factors allow arbitrary exponents at split primes and even exponents at inert primes, giving prime mean $1/2$. Restoring the powers of 2 preserves the upper bound by geometric summation. [Loughran and Matthiesen, Lemma 2.8](https://ems.press/content/serial-article-files/48228)

For the lower bound take any odd norm $m=A^2+B^2\le h/200$. The Gaussian integer $A+iB$ is invertible modulo $32$ because $m$ is odd. Choose $0\le c,d<32$ such that $(c+id)(A+iB)=u+iv\equiv5+5i\bmod32$. Then $k=c^2+d^2\le1922$, $u^2+v^2=km$, and both positive absolute coordinates are at least 5. The two square floors $\lfloor u^2/16\rfloor,\lfloor v^2/16\rfloor$ are odd elements of $V$, each at most $1922h/3200<h$. Their sum is $b=(km-18)/16\in B_h$ after sorting. A given $b$ allows at most 1922 possible multipliers $k\ge1$, each determining $m$. This proves the lower bound for large $h$, and adjusting constants covers the initial interval.

## Density bounds beyond the disjoint ranges

For $2\le h\le X$, even allowing overlaps, the number with $L(n)\le h$ is at most $V(2X)|B_h|\ll\sqrt X\,h/\sqrt{\log h}$. Taking $h=o(\sqrt{X\log X})$ makes this $o(X)$, as seen by separating $h\le X^{1/4}$ and $h>X^{1/4}$.

For $1\le h\le X/4$, there are $O(\sqrt X)$ possibilities for $s$, and any eligible $s$ is at least $X/4$. There are $O(1+h/\sqrt X)$ options for $t\in[s,s+2h]$ by the gap bound, and $O(\sqrt h)$ for $r\le 2h$. The number with $D(n)\le h$ is therefore $O(\sqrt{Xh}+h^{3/2})$. This proves the claimed density-zero result. With sufficiently small fixed constants, at least half the inputs simultaneously satisfy $L(n)\ge c\sqrt{X\log X}$ and $D(n)\ge cX^{2/3}$, by the same two bounds and the union bound.

## Pointwise bounds from shrinking spherical regions

Use the coset and shell already treated in [the odd-median count](AlmostUniversality.md). For even $n$ take $M=16n+11$ and coordinate residues $(3,7,7)\bmod16$. For odd $n$ take $M=16n+3$ and $(7,7,7)\bmod16$. Positive ordered points with coordinates at least 3 map to legal triples. The genus contribution $G(M)\gg_\epsilon M^{1/2-\epsilon}$ and the spinor contribution equals it on these shells. For any convex spherical region with piecewise smooth boundary, the count is its normalized area times $G(M)$ plus $O_\epsilon(M^{1/2-1/175+\epsilon})$. Uniformity in the region follows from the majorant and minorant in Lemma 1 and the level-dependent error in Theorem 3(ii). [Duke and Schulze-Pillot](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf)

In the positive hemisphere write $u=x/z,\ v=y/z$. A rectangle in these coordinates has great-circle edges and is convex. Its area element is $(1+u^2+v^2)^{-3/2}\,du\,dv$, up to the normalization constant. Choose $\sqrt\delta/4<u<\sqrt\delta/3$ and $\sqrt\delta/2<v<2\sqrt\delta/3$. Its area is comparable to $\delta$, its squared middle coordinate is $O(M\delta)$, and for the $\delta$ used below all coordinates exceed 3 for large $M$. Taking $\delta=M^{-1/175+\gamma}$ for any sufficiently small fixed $\gamma>0$ makes the main term dominate the error by using both estimates with $\epsilon<\gamma/3$. This gives the bound on $L(n)$.

For the other endpoint take $\sqrt\delta/8<u<\sqrt\delta/4$ and $1-\delta/2<v<1-\delta/4$. Its area is comparable to $\delta^{3/2}$ and $y^2/M=v^2/(1+v^2+u^2)=1/2+O(\delta)$. Taking $\delta=M^{-2/525+\gamma}$ makes the main term dominate. Since $M=16n+O(1)$, the odd middle summand is at least $n/2-O(n\delta+1)$. The thresholds for these pointwise estimates are ineffective.

The [reproducible checker](check-median-extremes.py) compares both exact identities with full sorted-triple enumeration on four intervals, and checks all 512 odd-norm residues in the Gaussian transfer. For example, among $65,536<n\le131,072$, exactly 10,176 inputs have $L(n)\le64$ and 1,672 have $D(n)\le64$. [Verification output](median-extremes-check.log)
