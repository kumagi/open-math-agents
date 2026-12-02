# Every mask on powers of three preserves irrationality

Start with an eventually periodic half-linear binary order. On an arbitrary subset of $1,3,9,27,\ldots$, reverse its bits. The new monotone factorial series is irrational for **every** subset. More generally replace 3 by any integer $a\ge3$. There is an exact classification of the differences on this family.

Let $j_1<j_2<\cdots$ be the exponents of the geometric sites where two masks really differ. For infinitely many differences, put $g=\limsup_i(j_{i+1}-j_i)$. If $g$ is finite, their signed difference is transcendental and has irrationality exponent exactly $a^g$. If $g=\infty$, their difference is Liouville. For finitely many differences it is rational. Thus, across infinite differences, the complete spectrum is $a,a^2,a^3,\ldots,\infty$. Each finite value is realized by the equally spaced exponents $0,g,2g,\ldots$; exponents $i^2$ realize infinity.

## Unequal gaps

Write $K_i=a^{j_i}$, $R_i=p_i/q_i$ for the reduced truncation and $e_i$ for its nonzero error. The proof of the [geometric-denominator estimate](GeometricGaps.md) only uses $K_{i-1}\le K_i/a$ to obtain $\log q_i\sim B_i$, where $B_i=K_i\log K_i$. Its tail argument applies without any change and gives $-\log e_i\sim B_{i+1}$. If $g=\infty$, the ratios $B_{i+1}/B_i$ are unbounded and these arbitrarily accurate distinct rational approximants prove the Liouville claim.

Suppose $g<\infty$. Then $B_{i+1}/B_i$ is bounded above and has limsup $a^g$, giving the lower bound on the exponent. For $T_i=1/(2q_i e_i)$,
$$
 \log T_i=B_{i+1}-B_i+o(B_i).
$$
Since $B_{i+1}\ge a B_i$, these thresholds increase eventually, and $\limsup_i \log q_i/\log T_{i-1}\le a/(a-1)$. For any denominator $q$ choose $T_{i-1}\le q<T_i$. A rational different from $R_i$ has distance at least $1/(2q q_i)$ from the series difference. The exponent contributed by such approximations is at most $1+a/(a-1)\le5/2<a$. The approximants equal to $R_i$ give limsup $a^g$, proving the formula.

## Consequences for a periodic baseline

Rational Taylor-coefficient E-functions at rational points form a ring of values: rescale the arguments to 1 and use addition and multiplication of E-functions. Every irrational member has exponent two by [Fischler–Rivoal](https://arxiv.org/abs/2312.12043), and rational numbers cannot have the approximations just exhibited. The [periodic baseline](PeriodicHalfLinear.md) belongs to this ring. An infinite mask puts the resulting series outside the ring; in particular the series is irrational. For a finite mask it is a rational translate of its transcendental baseline and has exponent two.

In the unbounded-gap case one obtains more. The ring of values of arbitrary algebraic-coefficient E-functions at algebraic points contains every algebraic number and contains no Liouville number. Thus a Liouville difference from the baseline forces the new series outside this larger ring, and hence to be transcendental. For example, independently reversing each geometric site with probability $1/2$ gives this conclusion almost surely: for every fixed length there are almost surely arbitrarily long runs of sites with no reversal, and reversals recur infinitely often. The same statement admits deterministic masks such as the square exponents. [Fischler–Rivoal on Liouville numbers](https://jep.centre-mersenne.org/articles/10.5802/jep.249/)
