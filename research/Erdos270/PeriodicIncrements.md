# A decision procedure for every eventually periodic increment sequence

Suppose a nondecreasing unbounded order $f$ has eventually periodic first differences. Given its finite prefix and one increment period, it is decidable whether $S(f)=\sum_{n\ge1}n!/(n+f(n))!$ is rational or transcendental. In the irrational case its irrationality exponent is exactly two. The procedure concerns individual inputs and leaves open whether any of them yield a rational value.

Let $p$ be the period and $a\ge1$ its total increase. Partition the tail by the $p$ residue classes of $n$. Each block takes the form
$$
 \sum_{k\ge0} \frac{(pk+C)!}{((p+a)k+C+d)!},
$$
with nonnegative integers $C,d$ (the first index and its order). Embed this block as the value at 1 of $F(z)=\sum_{k\ge0}(pk+C)! z^{ak}/((p+a)k+C+d)!$. At Taylor indices $ak$ its normalized coefficient is
$$
 \frac{(ak)!(pk+C)!}{((p+a)k+C+d)!}
 =\frac1{\binom{(p+a)k+C}{ak}\prod_{j=1}^{d}((p+a)k+C+j)} .
$$
Every other Taylor coefficient is zero. The nonzero normalized coefficients are positive and at most one. Their denominators for $k\le K$ divide $\operatorname{lcm}(1,\ldots,(p+a)K+C+d)^{d+1}$, whose logarithm is $O(K+1)$ by Chebyshev. These two arithmetic facts are [kernel-checked](PeriodicIncrements.lean). [Axiom report](increments-axioms.log)

The ratio of consecutive displayed coefficients **before** normalization is a rational function of $k$ given by $p$ numerator factors and $p+a$ denominator factors. This recurrence constructs a linear differential equation for their ordinary generating function: replace an index $k$ by the Euler operator and multiply by the variable to shift one coefficient. A constant inhomogeneous term is killed by one Euler derivative. Polynomial substitution $z\mapsto z^a$ preserves differential finiteness. Hence $F$ is a rational Taylor-coefficient E-function. Adding all blocks and the rational finite prefix gives another such E-function $E(z)$ with $E(1)=S(f)$. It is a transcendental function, since it is entire with infinitely many strictly positive Taylor coefficients and an entire algebraic function must be a polynomial.

The input yields an annihilating differential equation and arbitrarily many exact coefficients by rational arithmetic. The Adamczewski–Rivoal algorithm therefore computes the finite exceptional algebraic arguments of $E$ and their exact algebraic values. Test whether 1 occurs. Any algebraic value of a rational-coefficient E-function at a rational argument is rational (apply the linear-independence theorem of Fischler–Rivoal to 1 and the value). Any irrational such value has irrationality exponent two. [Adamczewski–Rivoal, exceptional values algorithm](https://arxiv.org/abs/1708.00217) · [Fischler–Rivoal, independence over the algebraic numbers](https://jep.centre-mersenne.org/articles/10.5802/jep.249/) · [Fischler–Rivoal, rational approximation](https://arxiv.org/abs/2312.12043)

This covers every finite increment word of positive total, including arbitrary rational mean slope. The earlier [fixed integer-affine result](https://github.com/clambro/erdos-270-transcendence) gives transcendence for its class. For mean slope one half, the [explicit differential system](PeriodicHalfLinear.md) permits much smaller concrete tests.
