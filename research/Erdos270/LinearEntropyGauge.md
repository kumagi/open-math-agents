# Exact Hausdorff gauge transition at positive linear order growth

Ordinary Hausdorff dimension is zero for monotone orders with $f(n)/n\to\lambda>0$. Define the finer gauge
$$
 h_c(r)=\exp\!\left(-c\,\frac{\log(1/r)}{\log\log(1/r)}\right)
$$
for sufficiently small $r$ and $c>0$. Fix $f(1)=2$. Among monotone orders with $f(n)/n\to\lambda$, the attainable sums have infinite $h_c$-measure for $0<c\le C(\lambda)$ and zero $h_c$-measure for $c>C(\lambda)$, where
$$
 C(\lambda)=\frac{(1+\lambda)\log(1+\lambda)-\lambda\log\lambda}{\lambda}.
$$
If every increment is zero or one and $0<\lambda<1$, the same statement holds with critical constant
$$
 C_{\rm bin}(\lambda)=\frac{-\lambda\log\lambda-(1-\lambda)\log(1-\lambda)}{\lambda}.
$$
For binary slope one the measure is zero for every $c>0$. The unrestricted and binary constants at slope one half are $3\log(3/2)+\log2$ and $2\log2$, respectively. Allowing a different fixed initial order at least two, or changing finitely many initial terms, gives the same thresholds.

## Counting prefixes and separating individual paths

Use $T(n,h)=n!/(n+h)!$ and the [plateau tail](PrefixCoverLaw.md). A prefix through $n$ with last height $h$ has image inside an interval of length $W(n+1,h)$. Uniformly for $h/n$ in a compact subinterval of $(0,\infty)$,
$$
 -\log W(n+1,h)=h\log n+O(n).
$$
Two divergent orders first differing at $k$, with lesser height $r\ge2$, have sums separated by at least $T(k,r)-W(k,r+1)\ge T(k,r)/2$. For a fixed path $f$, any path differing in its first $n$ entries therefore has distance at least $g_n(f)=T(n,f(n))/2$. This follows since $k\le n$ and $r\le f(k)\le f(n)$. In particular an interval through $S(f)$ of diameter strictly less than $g_n(f)$ meets only its length-$n$ prefix image.

For unrestricted increments, fixing their total $h-2$ in $n-1$ positions gives $\binom{n+h-4}{h-2}$ possibilities for $n\ge2$. Its logarithm at $h/n\to x>0$ is $nH(x)+o(n)$, where $H(x)=(1+x)\log(1+x)-x\log x$. With binary increments the binomial is $\binom{n-1}{h-2}$ and $H(x)=-x\log x-(1-x)\log(1-x)$. Stirling's bounds are uniform for $x$ near the fixed interior slope; the binary entropy bound extends continuously to slope one. For a prefix with $h/n=x$ the logarithm of its gauge cost is $-cxn+o(n)$. If $c>H(\lambda)/\lambda$, a fixed sufficiently small band around $\lambda$ makes $H(x)-cx$ uniformly negative. At each large $n$ the total cost of that band tends exponentially to zero. Taking the countable union over starting indices for the eventual band gives the upper bound.

## Infinite measure at the critical constant

Use independent geometric increments of mean $\lambda$ in the unrestricted case, with probability $\lambda^j/(1+\lambda)^{j+1}$ at $j=0,1,\ldots$. In the binary case use Bernoulli probability $\lambda$. Let $\mu$ denote the resulting distribution of sums. Both increment laws have a finite moment generating function near zero. Exponential Markov bounds on the centered sum (take a parameter of order $n^{-1/3}$) give a summable bound $2e^{-c_0 n^{1/3}}$ for deviations exceeding $n^{2/3}$ after adjusting constants. Thus almost surely $f(n)=\lambda n+O(n^{2/3})$. The log probability of its prefix is $-H(\lambda)n+O(n^{2/3})$, directly from the product probabilities.

For such a path write $L_n=-\log g_n(f)$. The factorial product yields $L_n=\lambda n\log n+O(n)$ and $\log L_n=\log n+\log\log n+\log\lambda+O(1/\log n)$. At $C=H(\lambda)/\lambda$ this gives
$$
 C\,L_{n+1}/\log L_{n+1}
 =H(\lambda)n-H(\lambda)n\,\log\log n/\log n+O(n/\log n).
$$
For $g_{n+1}\le |I|<g_n$ and $S(f)\in I$, the ratio $\mu(I)/h_C(|I|)$ is bounded above by the prefix probability divided by $h_C(g_{n+1})$. The displayed negative correction dominates the $O(n^{2/3})$ fluctuation in the log probability, so the ratio tends to zero. To pass to Hausdorff measure, for each $B$ select a set of paths of probability at least $1/2$ where the ratio is at most $1/B$ below a common scale (these sets increase to full measure as the scale decreases). A fine interval cover of their values costs at least $B/2$. Letting $B$ grow proves infinite critical measure. Larger gauges $h_c$ for $c<C$ inherit it.

More generally, prescribe the limiting frequencies $p_i$ of a fixed finite alphabet of distinct nonnegative increment sizes $d_i$, restricting increments to this alphabet. If $H=-\sum p_i\log p_i>0$ and $\lambda=\sum p_i d_i>0$, the same threshold is $H/\lambda$. The upper bound uses the multinomial count for the frequency vector in a small neighborhood. The lower bound uses independent choices with probabilities $p_i$ (omit zero-probability symbols), with each frequency count deviating by $O(n^{2/3})$ almost surely. These results concern growth and dimension and do not assert irrationality of every such series.
