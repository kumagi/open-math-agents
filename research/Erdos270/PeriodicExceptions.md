# An effective finite search over all translates of a given period

For a nondecreasing factorial order with eventually periodic increments of mean one half, write the eventual profile as $f(2k)=k+c_r$, $f(2k+1)=k+d_r$, $r=k\bmod p$. The period is $p$ in pairs and $2p$ in increments. Put $C=\min c_r$. Every such series is transcendental of irrationality exponent two in either range
$$
 C\le 101-p \qquad\text{or}\qquad C\ge 4+(5p)^3.
$$
Consequently for each given $p$, rational examples at **any** vertical translate can be listed by a finite effective procedure, up to rational changes of the initial terms. The [previous decision](PeriodicDecision.md) tested individual offset lists. Here the search over lists of *all* integer offsets terminates.

Indeed $c_r\le d_r\le c_{r+1}+1$ implies $c_{r+1}\ge c_r-1$, whence $\max c_r\le C+p-1$ by moving forward from a maximum to a minimum. There are finitely many normalized profiles. We prove the stronger lower-side statement for all profiles with $\max c_r\le100$, independently of the period.

## No lower cutoff on the offset strip

Use the Laurent coefficients of the $T$ coordinate from the [cyclic criterion](PeriodicDecision.md). Let $v$ be the 3-adic valuation, $v(0)=+\infty$. For $c=-m$ with $m\ge0$, the even block has smallest $T$ valuation $1-2m$ attained at the unique lag $-m$. The odd block at $d=-m$ has smallest valuation $-2m$ at the same unique lag.

At $m=0$ the two blocks are $J+3T$ and $J+2T$. Each further step applies $3\theta+s$ for an integer $s$. These blocks have zero $B_1$ component. If the old $T$ minimum is $t$ and all $J$ coefficients have valuation at least $t-1$, then at lag $h$ the same-lag contributions to the new $T$ are $3J_h+(s-3h)T_h$, of valuation at least $t$. The contribution from lag $h$ to lag $h-1$ is $3x_0 T_h$, of valuation $v(T_h)-2$. Hence the new minimum $t-2$ occurs at the single shifted lag. The new $J$ contributions are $(s-3h)J_h+T_h/3$ and $(3x_0/2)T_h$ at the shifted lag, preserving the required lower bound. This proves the assertion inductively.

If $\max c_r\le100$, every positive-offset $T$ coefficient occurring has valuation at least $-46$, by the [exact cutoff calculation](negative-tail.py). [Output](negative-tail-100.log) If $C=-m\le-24$, the even minimum $1-2m$ is strictly smaller than $-46$. Among negative and zero blocks the even and odd candidate minima have opposite parity. The most negative valuation thus comes from one parity and one offset only, always at the same lag. In any cyclic row receiving such a contribution, there is exactly one occurrence at that lag. All other contributions have strictly larger valuation, so the row cannot vanish. The remaining range $-23\le c_r\le100$, $c_r\le d_r\le101$, is exhausted by the [modular alphabet sieve](strip-sieve.py). [Full signed-strip elimination](strip-signed-100.log) The [Lean checks](PeriodicRank.lean) verify the rule that each letter requires support at each lag and verify the earlier three Fourier pivots. [Axiom report](rank-axioms.log)

## The large positive tail

Define positive sequences, with a negative factorial in a denominator interpreted as zero,
$$
 U_m=\sum_{h\ge0}\frac1{(2h)!(m-3h)!},\qquad
 V_m=\sum_{h\ge0}\frac1{(2h+1)!(m-3h)!}.
$$
The zero-mode $B_1$ coefficient of $E_c$ is $-V_{c-3}/3$, and that of $O_d$ is $U_{d-2}/3$ (for $c,d\ge2$). To see this, only poles $s=3+3h$ contribute to the primitive under partial fractions. Its coefficient for the even block at lag $h$ is $-1/[3(2h+1)!(c-3-3h)!]$. The starting primitive residue is $-1/3$ before the last factorial. Each step multiplies its absolute prefactor by
$$
 \frac{(9h^2-1)/(9x_0(h+1/2))}{(3h-1)(3h)(3h+1)}
 =\frac{1}{2h(2h+1)}.
$$
For the odd block evaluation of $2k+1$ at $k=-(3+3h)/3$ gives the extra factor $-(2h+1)$, and the final denominator index increases by one. Summing the lags proves both formulas.

For $s=0,1$ let $g_s(m)$ be the expectation of $b/(a+1)$ under weights $1/(a!b!)$ with $a=2h+s,\ b=m-3h\ge0$. For $m\ge27$ we have $g_s(m)\le 4 m^{-1/3}$. Indeed shifting $h$ by one gives $\mathbb E[b(b-1)(b-2)]=\mathbb E[a(a-1)]\le m^2$, including the boundary $s(s-1)=0$. Jensen thus gives $\mathbb E[b]\le2+m^{2/3}$. On $a+1\ge m/3$ the contribution is at most $3(2+m^{2/3})/m$. On $a+1<m/3$, we have $b>m/2$, hence
$$
 \frac{b}{a+1}=
 \frac{b(b-1)(b-2)}{(a+1)(a+2)}
 \frac{a+2}{(b-1)(b-2)}
 \le \frac3m\,\frac{b(b-1)(b-2)}{(a+1)(a+2)} .
$$
For example $a+2\le m/3+1\le 2m/5$ and $b-2\ge3m/8$ suffice. The expectation of the final factorial ratio is at most one, since multiplying a weight by it gives the next weight. Combining the bounds gives $3m^{-1/3}+9/m\le4m^{-1/3}$.

Direct reindexing yields
$$
 \frac{V_{m-1}}{U_m}=g_0(m),\qquad
 \frac{U_{m+1}}{V_{m-1}}=g_1(m-1)+\frac{1}{(m+1)!\,V_{m-1}}
 \le g_1(m-1)+\frac{1}{m(m+1)}.
$$
Thus for every $m\ge 2+(5p)^3$,
$$
 U_m>p V_{m-1},\qquad V_{m-1}>p U_{m+1}.
$$
The same inequalities at succeeding indices show that both $U_m$ and $V_{m-1}$ decrease strictly from there on. Set $m=C-2$. If $\min d_r=C$, the odd sum contains $U_m$ and the even sum is at most $pV_{m-1}$. If $\min d_r>C$, the odd sum is at most $pU_{m+1}$ and the even sum contains $V_{m-1}$. In either case the signed zero-mode primitive coefficient is nonzero. The [independence theorem and E-value approximation bound](PeriodicDecision.md) finish the argument. This large-positive argument uses only $c_r\le d_r$.

The bounds concern periodic increments of fixed mean. The root conjecture for arbitrary nondecreasing orders remains open.

## Complete result through period 28 in increments

For every $1\le p\le14$, there are **no rational exceptions at any translate or any monotone profile**. Hence every nondecreasing order with eventually periodic increments of mean one half and some increment period at most 28 has transcendental series and irrationality exponent two. Here the order can have arbitrarily large jumps in its initial finite segment.

For the positive-tail cutoff write the generating series as $e^z\cosh(z^{3/2})$ and $e^z\sinh(z^{3/2})/z^{3/2}$. Differentiation gives the rational positive recurrences
$$
 2(m+1)U_{m+1}=2U_m+3V_{m-2},\qquad
 (2m+5)V_{m+1}=2V_m+3U_{m+1}.
$$
Start at $U_0=V_0=1$ and set negative subscripts to zero. The [interval checker](periodic-cutoffs.py) uses directed lower and upper rounding after every positive arithmetic operation. It checks both strict comparisons from the earlier argument up to the analytic cutoff. The smallest cutoff certified this way is $m=4$ for $p=1$, $m=112$ for $p=4$, and $m=4312$ for $p=14$. [All cutoffs](periodic-cutoffs.log)

It remains to test $100-p\le m<\mathrm{cutoff}(p)$, where $C=m+2$. Sort the $p$ even offsets, subtract $C$, and write them as $e_i$. Every height from the minimum to the maximum occurs because a forward step can drop by at most one. Thus $e_1=0$ and adjacent sorted offsets differ by zero or one. The sorted odd offsets $o_i$ after subtracting $C$ satisfy $e_i\le o_i\le e_i+1$: before sorting, the even offsets bound the odd offsets below termwise, and the cyclically shifted even offsets plus one bound them above. Consequently every zero row family would require
$$
 \sum_{i=1}^p\{U_{m+e_i+b_i}-V_{m+e_i-1}\}=0,\qquad b_i\in\{0,1\}.
$$
The [modular verifier](periodic-small-periods.cpp) tests every such sorted even list and every bit choice, even if the odd list constructed this way is not sorted. It splits the list into two contiguous sections, stores the negatives of the possible left sums by allowable starting height of the right section, and tests every right sum against that set. It operates modulo $1000000007$ and $1000000009$ simultaneously. Both primes exceed the recurrence denominators. A rational zero would give a match modulo both. The [run through all 14 paired periods](periodic-small-periods.log) found none. The first three periods require no middle computation since the certified negative and positive ranges overlap.

Run the cutoff script with argument 14, then pass its transcript to the compiled C++17 verifier. An [independent exact check](check-periodic-exceptions.py) compares individual primitive lags, both positive recurrences, and four interval cutoffs against the defining factorial fractions. [Check output](periodic-exceptions-check.log) These enumerations are external to the Lean kernel.
