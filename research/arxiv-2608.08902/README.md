# A flat Euler-product obstruction to reconstruction

The hypotheses in [Cheng, Coman, Fantini and Rella, arXiv:2608.08902v1, Conjecture 3](https://arxiv.org/html/2608.08902v1#S2.SS4.SSS2) do not distinguish a series from its sum with the flat function below. This uses the definition of an L-function in Definition 2.3 and the paper's normalization of the Mellin transform in Eq. (23).

## Construction

Let `p_j` be the primes in increasing order, indexed by the nonnegative integers. For a squarefree integer `n`, set
`a_n = ∏_{p_j | n} (−p_j^(−j))`. Set `a_n=0` for other positive integers. In particular, `a_1=1`. Define

```text
D(s) = Σ_{n≥1} a_n n^(−s) = ∏_{j≥0} (1 − p_j^(−s−j)),
h(τ) = Σ_{n≥1} a_n exp(2πi n τ).
```

For every integer `k ≥ 0`, the absolute moment equals
`Σ |a_n| n^k = ∏_j (1+p_j^(k−j)) < ∞`. The equality follows by expanding the finite products and taking their monotone limit. The factors with `j>k` have increments at most `2^(k−j)`, so the product is finite. This gives absolute and locally uniform convergence of the Dirichlet series on the whole complex plane. Absolute convergence justifies expansion of the displayed Euler product on every bounded region. Consequently D is an entire L-function in the sense of Definition 2.3. Its value at every nonpositive integer `−k` is zero because the local factor at `p_k` is zero.

On the imaginary axis, termwise Mellin integration gives
`∫_0^∞ t^(s−1) h(it) dt = Γ(s)(2π)^(−s) D(s)` for `Re(s)>0`. For absolute integrability the sum of the term norms is bounded after integration by
`Γ(Re(s))(2π)^(−Re(s)) Σ |a_n| n^(−Re(s))`. Thus D is exactly the normalized transform of h. As `t→∞`, `exp(2πt)h(it)→1` by dominated convergence. In particular h is nonzero.

For every `M≥1` and every complex `z` with `Re(z)≤0`, the integral Taylor remainder for each exponential along the segment from 0 to z satisfies
`|exp(nz)−Σ_{k<M}(nz)^k/k!| ≤ n^M |z|^M/M!`. Subtract the Taylor polynomials in the sum for h. All their terms sum to zero because `Σ a_n n^k = D(−k)=0`. Therefore, uniformly for `Im(τ)>0`,

```text
|h(τ)| ≤ (2π|τ|)^M / M! · Σ_{n≥1} |a_n| n^M .
```

Its asymptotic series at zero is identically zero, including on tangential approaches.

## Applying the construction

For any instance of Conjecture 3, add h to one component of the original vector. The normalized Mellin transform in that component is still a finite linear combination of L-functions. The entire formal asymptotic series is unchanged, so the Gevrey coefficient bound, the Borel singularities, their local germs, and all Stokes data in Definition 2.5 are the same. The vectors differ on any nonempty open resummation domain by holomorphic uniqueness. The median sum of one formal series in one direction cannot equal both.

For an explicit instance using the paper's asymptotic expansion, take `g=g_{3,1}−g_{3,2}` from Eq. (48) and `G(τ)=g(τ)−2g(2τ)+g(4τ)`. The two cancellations `1−2+1=0` and `−2 log 2+log 4=0` remove the constant and logarithmic terms in Eq. (50b), and the inverse-power term is already absent in the difference `g`. The normalized Mellin transform of G is
`−(1−2^(−s))² ζ(s+1)L(s,χ)`, where χ is the odd character modulo 3. This is an Euler product with a changed local factor at 2. See Eqs. (94) and (96).

The simple pole tower of the Gevrey tail of g in Eqs. (55)–(59) has residues proportional to the multiplicative coefficients
`b_m=Σ_{d|m} χ(d)/d` for `m>0`, with the same parity on the negative side as in Eq. (57). Rescaling τ rescales the pole locations inversely and preserves these residues in the paper's Borel convention. In the refined tower with one fourth the spacing, the residues for G are proportional to
`b_m−2[2|m]b_(m/2)+[4|m]b_(m/4)`. For `m=2^e u` with u odd, write `r=−1/2`. The factor multiplying the nonzero odd part `b_u` is 1 for `e=0`, `r−1` for `e=1`, and `r^(e−1)(r−1)` thereafter. Thus the new tower has no gaps. The Dirichlet series of its residues is
`(1−2·2^(−s)+4^(−s))L(s+1,χ)ζ(s)`, a linear combination of scaled L-functions as in Eq. (38). This supplies the Definition 2.5 hypotheses for G in the paper's convention. Both G and G+h are admissible, with median direction π/2.

The obstruction concerns the printed class of L-functions and the printed condition on formal Gevrey coefficients. It does not assert that the same perturbation satisfies an additional prescribed functional equation or a uniform Gevrey bound on remainders. Neither additional condition is present in the stated reconstruction conjecture.

## The subgroup in Conjecture 4

Definition 2.2 and Conjecture 4 allow an arbitrary subgroup of the modular group. The identity subgroup makes the cocycle zero for every holomorphic vector. For integer-exponent q-series, the infinite translation subgroup also makes the weight-zero cocycle with identity multiplier zero. A specification such as a particular subgroup containing a matrix with nonzero lower-left entry would be an extra condition.

## Lean verification

[Flat.lean](Flat.lean) verifies the absolute moments, their vanishing, the
uniform flatness bound and nonvanishing at a point, prime-index injectivity,
the absolute Euler product, and holomorphy of both series. The Mellin
integral and the application to the paper's seed and conjectures are
proved above in mathematical prose.

With this repository's pinned FormalConjectures toolchain and Mathlib,
run the following from the repository root after `tools/oma.sh setup`.

```sh
cd .oma/formal-conjectures
lake env lean ../../research/arxiv-2608.08902/Flat.lean
```
