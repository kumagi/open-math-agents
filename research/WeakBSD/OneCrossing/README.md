# A one-crossing criterion for central order two

This verifies the analytic implication in @travelingkitty's Left to Solve
note #523151 on the
[dyadic BSD rank comparison](https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3).
The example motivating the criterion is the elliptic curve 389a1.

Let `F` be a weight-two cusp form and restrict it to the imaginary axis
scaled by a positive real number. Assume the resulting kernel `G`
satisfies `G(1/t) = t² G(t)` on the positive real axis, is real for
`t > 1`, and integrates to zero on `(1,∞)`. If it is nonpositive on
`(1,T)` and strictly positive on `(T,∞)` for some `T > 1`, then its
Hecke L-function has Taylor order exactly two at one.

For the moment inequality, subtract the constant `log(T)²` from the
log-square weight. The resulting product with the kernel is everywhere
nonnegative and positive on an interval, and the subtracted term has
zero integral. Lean also checks both differentiations of the Mellin
transform using the logarithmic multiplier, the reciprocal change of
variables splitting the transform into reflected tails, and the
invariance of order under the nonzero scale and Gamma factors. The final
theorem uses the same `ModularForm.L` and iterated derivatives as the
BSD step. Integrability and power decay follow from the existing
strong functional-equation pair for cusp forms.

Applying the theorem to 389a1 in Lean still requires a coefficient-matched
cusp form with the specified inversion symmetry, its exact central
vanishing, and the translation of the sign certificate to that kernel.
The division quotient and Tate–Shafarevich data are separate hypotheses
for the rank comparison on an individual curve.

Run `lake env lean /absolute/path/to/Crossing.lean` in the pinned
FormalConjectures checkout. The check used Lean 4.33.1 and
FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
