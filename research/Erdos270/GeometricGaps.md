# Prescribed irrationality exponents from geometric perturbations

Let $S(b)$ be the monotone half-linear factorial series with bit word $b$. Suppose the indices where two words differ are $K_1<K_2<\cdots$, with $K_{j+1}/K_j\to\alpha>1$. Finite initial changes are harmless. Put $D=S(b)-S(c)$ and let $\mu$ denote the irrationality exponent. Then $D$ is irrational and
$$
 \max(2,\alpha)\le\mu(D)\le\max\left(\alpha,1+\frac{\alpha}{\alpha-1}\right).
$$
In particular $\mu(D)=\alpha$ for every $\alpha\ge(3+\sqrt5)/2$. Taking $K_j=\lfloor\alpha^j\rfloor$ (omitting any initial repetitions) explicitly realizes every exponent in this interval. For $\alpha>2$ the difference is transcendental by [Roth's theorem](https://doi.org/10.1112/S0025579300000644). The signs of the differences at individual sites can be arbitrary.

For example, modifying the all-zero word at $1,3,9,27,\ldots$ gives a monotone factorial series whose difference from the unperturbed sum has irrationality exponent exactly 3. The modified series itself is irrational: if it were rational, the difference would be the unperturbed E-value shifted by a rational number and would have exponent two. The same conclusion holds when the baseline is any [eventually periodic word](PeriodicHalfLinear.md) and $\alpha>2$. This argument uses the [Fischler–Rivoal theorem](https://arxiv.org/abs/2312.12043).

## The reduced denominators of the truncations

The change at one bit has magnitude
$$
 \delta_k=\frac{3(2k+2)!}{2(3k+4)!}
          =\frac{3}{2(k+2)!\binom{3k+4}{k+2}}.
$$
Write $R_j=p_j/q_j$ in lowest terms for the signed sum of the changes through $K=K_j$, with $q_j>0$. Every term through $K$ has denominator dividing
$$
 B(K)=2(K+2)!\operatorname{lcm}(1,\ldots,3K+4).
$$
The binomial coefficient divides that lcm and the factorial factor divides $(K+2)!$. Chebyshev's bound on the lcm gives $\log q_j\le\log B(K)\le K\log K+O(K)$. [Lean denominator and logarithm bounds](GeometricGaps.lean)

For the matching lower bound put $L=K_{j-1}$, $m=\lfloor K/(\log K)^2\rfloor$. For each prime $p\le m$,
$$
 v_p((K+2)!)-v_p((L+2)!)\ge\lfloor(K-L)/p\rfloor.
$$
Uniformly over those primes the right side eventually exceeds $\log_2(3L+4)+2$ since $L/K\to1/\alpha<1$. The valuation of the lcm in $B(L)$ is at most $\log_2(3L+4)$. Thus the reduced denominator of the newest $\delta_K$ has strictly larger $p$-valuation than $q_{j-1}$, even allowing cancellation of its numerator 3. Adding two rationals of different denominator valuations preserves the larger valuation when it is positive. Hence for all $p\le m$, $v_p(3q_j)\ge v_p((K+2)!)$.

Writing $l=\lfloor K/m\rfloor$, we have $(m!)^l\mid(lm)!\mid(K+2)!$, and every prime in $m!$ is at most $m$. Consequently $(m!)^l\mid 3q_j$. Stirling's elementary logarithmic estimate now gives $\log q_j\ge l\log(m!)-\log3=(1-o(1))K\log K$. Combined with the upper bound,
$$
 \log q_j\sim K_j\log K_j.
$$
The argument applies unchanged when the signs vary. [Factorial block divisibility](GeometricGaps.lean)

## Approximation and the upper bound on the exponent

The ratio $\delta_{k+1}/\delta_k$ is $(2k+3)(2k+4)/[(3k+5)(3k+6)(3k+7)]<1/(3k+7)$. Thus after any $K_j$ the first omitted term at $J=K_{j+1}$ dominates every subsequent signed sum. In particular $|D-R_j|=\delta_J(1+O(1/J))>0$ for all large $j$. The factorial ratio has $J+2$ factors in its denominator, each between $2J+3$ and $3J+4$, so $-\log|D-R_j|\sim J\log J$. The resulting truncation exponent tends to $\alpha$. Since $\alpha>1$, rational $D$ would violate the bound $|D-p_j/q_j|\ge1/(\mathrm{den}(D)q_j)$, proving irrationality. Dirichlet approximation gives the additional lower bound two.

Put $e_j=|D-R_j|$ and $T_j=1/(2q_j e_j)$. Then $\log T_j\sim(\alpha-1)K_j\log K_j$, so the $T_j$ are eventually strictly increasing to infinity. Given a sufficiently large reduced denominator $q$, select $j$ with $T_{j-1}\le q<T_j$. If $p/q=R_j$ its approximation exponent tends to $\alpha$. Otherwise $|p/q-R_j|\ge1/(q q_j)$, and $q<T_j$ implies $|D-p/q|\ge1/(2q q_j)$. But $\log q_j/\log T_{j-1}\to\alpha/(\alpha-1)$, proving the stated upper bound. Solving $\alpha\ge1+\alpha/(\alpha-1)$ gives the threshold.

The [kernel report](geometric-axioms.log) covers the exact coefficient, successive ratio, common denominator, log bound and factorial block divisibility. The valuation and Diophantine approximation arguments are written proofs. [Exact rational computation](geometric-denominators.py) · [Finite diagnostic values](geometric-denominators.log)
