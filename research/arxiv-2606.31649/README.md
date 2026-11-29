# Effective equidistribution for weighted affine boxes

Koymans and Smith's [Example 6.3](https://arxiv.org/html/2606.31649v1#S6)
uses a weighted affine height and asserts the effective equidistribution
condition of Definition 6.1. The Lean file proves the counting inequality
with explicit constants. This establishes a hypothesis used in Conjecture 2.
The conjecture's Selmer and Tamagawa moment bounds remain open in general.

Take positive integer weights `kᵢ` bounded above by `K`. For a real
height bound `H ≥ 1`, the admissible points are the Cartesian product of
integer intervals

```text
[-floor(H^(1/kᵢ)), floor(H^(1/kᵢ))].
```

For every positive integer modulus `r` and every residue vector, the
fraction of points in that residue class differs from `r^(-d)` by at
most `d H^(-1/K)`, where `d` is the dimension. The count on each
coordinate interval deviates by at most one from the length divided by
`r`. The product discrepancy is at most the sum of the individual
discrepancies in relative frequency, since all the frequencies lie in
`[0,1]`. Each interval contains at least `H^(1/K)` integers.

For positive squarefree `a), use `r = a²`. The local cardinality is
`#A^d(Z/p² Z) = p^(2d)`, so the product of the inverse local
cardinalities is `a^(-2d)`. Take `c = 1/(2K)` and
`C = max(1,d^(2K))`. For `H > C` the discrepancy is at most
`H^(-c)`. This applies to every positive squarefree `a`, including the
moduli restricted by Definition 6.1.

The geometric-height identification uses the morphism given by the
coordinates `[b₁^k₁ : ... : b_d^k_d : 1]`. On the last projective chart
the coordinate ring of the source is finite over the coordinate ring
of the target, with monomial generators of exponents less than the
corresponding weights. The map to projective space is therefore
quasi-finite. The integer coordinates are primitive, so their
multiplicative projective height is
`max(1, |b₁|^k₁, ..., |b_d|^k_d)`. For `H ≥ 1) this has the same
height sublevel sets as the expression in Example 6.3.

Run `lake env lean /absolute/path/to/AffineBox.lean` from the project's
FormalConjectures checkout. The check used Lean 4.33.1 and
FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
Lean verifies the interval, product, weighted sublevel set, and local
mass calculations as well as the final numerical discrepancy bound.
The geometric-height identification above is in ordinary mathematical prose.
