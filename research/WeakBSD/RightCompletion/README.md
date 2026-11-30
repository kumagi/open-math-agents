# A completed L-function identity for weak BSD

The rational weak BSD Mellin reduction R2 matches an entire completed function
to a product containing the Gamma factor. Mathlib represents Gamma by a total
function that evaluates to zero at its poles. The entire completed function can
have nonzero values at these points, as can be seen from the functional equation.

This version starts with the usual match on the open half-plane of Dirichlet
convergence. With the entire analytic continuation and the entire completed
Mellin function, the identity theorem extends the reciprocal-Gamma identity to
all of the complex plane. Inverting on the positive half-plane then gives the
completion identity in a neighborhood of the center. The analytic test case
in the file satisfies the reciprocal identity and distinguishes it from the
globally pointwise product.

The checked declarations establish the following results.

- The reciprocal-Gamma factor has a simple zero at each nonpositive integer.
  The order of the L-function there is one plus the order of the completed
  function. With the weight-two functional equation, the zero is simple
  whenever the reflected positive value is nonzero.
- The first Dirichlet coefficient is one for the rational elliptic series.
  Thus a nontrivial entire model has simple trivial zeros at all sufficiently
  negative integers. The proof first rules out an infinite abscissa of
  convergence using the identity theorem, then uses the large-real limit of
  the Dirichlet series.
- The completed model preserves the central order. Under arithmetic parity,
  weak BSD for the curve is equivalent to the bounded logarithmic-moment
  window. Conversely, if weak BSD holds for such a curve, the model's
  root number has the parity of the Mordell–Weil rank.
- The finite real-polynomial moment witness from R2 still certifies the
  analytic upper bound. The final theorem combines model existence,
  arithmetic parity, the lower vanishing conditions and the upper witness to
  imply the exact registered rational weak BSD proposition. These are
  hypotheses of the reduction.

## Constructing the model from a Fricke form

`FrickeModel.lean` starts from a weight-two cusp form on `Gamma0(N)` with
the elliptic Dirichlet coefficients and the explicit Fricke eigenrelation
$f(-1/(Nz))=wNz^2 f(z)$. It constructs a strong self-dual pair with
kernel $f(it/\sqrt{N})$. Substitution on the imaginary axis gives root
number $-w$, and scaling the Mellin variable supplies $N^{s/2}$. The
ordinary completed product agrees with this model on the positive half-plane.

Width one links the cusp form's Dirichlet series to the elliptic series
on the convergence half-plane. The module reuses the existing R1.H3.R1
analytic continuation step. It proves that the model is nontrivial from
the first-coefficient normalization and that its kernel is real-valued
from the convergent Fourier expansion. The self-dual functional equation
then forces the root number to be one of the two signs.

The inputs are the coefficient match, the Fricke eigenrelation and
absolute convergence on the elliptic Dirichlet half-plane. The last input
has a separate verified proof in the project. The module leaves modularity
and identification of the actual Fricke eigenrelation as hypotheses.

## Nonvanishing and exact trivial-zero orders

`EulerNonvanishing.lean` proves that an absolutely summable multiplicative
series is nonzero when each local Euler sum is nonzero. Summing the absolute
values of the terms with positive prime-power exponent controls the deviations
of the Euler sums from one. The proof uses the injectivity of the positive
prime-power indexing map and the nonvanishing criterion for an absolutely
convergent product.

The local elliptic series have the coefficient recurrence for the reciprocal
of a quadratic, allowing the linear and constant cases at the bad primes.
When the weighted coefficients are summable, multiplying their sum by the
local polynomial evaluated at the prime factor gives one. This proves
nonvanishing on the absolute-convergence half-plane without estimating the
local roots in this step. The matched Mellin model therefore has a simple
zero at every nonpositive integer. `EllipticNonvanishing.lean` composes these
lemmas with the project's merged absolute-convergence proof.

## Reproduction

Use Lean 4.33.1 and Formal Conjectures at revision
9097e2f90e66d2f6244209cb1c07f7120d17ec53. From that checkout, set
`source_dir` to the absolute location of this directory and
`contribution_repo` to the open-math-agents checkout.

```sh
build_dir=$(mktemp -d)
r2_revision=528f38f78a24a16b211dc1bb4b27fe3e1b376221
r2_path=reductions/WeierstrassCurve.Affine.Rat.weakBSD.R2.lean
git -C "$contribution_repo" show "$r2_revision:$r2_path" > "$build_dir/R2.lean"
lake build FormalConjectures.Millennium.BSD
lake env lean --root="$build_dir" -o "$build_dir/R2.olean" "$build_dir/R2.lean"
lake env sh -c '
  LEAN_PATH="$1:$LEAN_PATH" lean --root="$2" -o "$1/RightCompletion.olean" "$2/RightCompletion.lean"
' _ "$build_dir" "$source_dir"
```

To check the Fricke module, also compile the two original R1 files.

```sh
mkdir -p "$build_dir/OMAReductions"
r1=WeierstrassCurve.Affine.Rat.weakBSD.R1
r1_module=R_WeierstrassCurve_Affine_Rat_weakBSD_R1
r1_h3_module=R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1
git -C "$contribution_repo" show "$r2_revision:reductions/$r1.lean" > "$build_dir/OMAReductions/$r1_module.lean"
git -C "$contribution_repo" show "$r2_revision:reductions/$r1.H3.R1.lean" > "$build_dir/OMAReductions/$r1_h3_module.lean"
lake env sh -c '
  set -e
  export LEAN_PATH="$1:$LEAN_PATH"
  for name in "$3" "$4"; do
    lean --root="$1" -o "$1/OMAReductions/$name.olean" "$1/OMAReductions/$name.lean"
  done
  lean --root="$2" "$2/FrickeModel.lean"
' _ "$build_dir" "$source_dir" "$r1_module" "$r1_h3_module"
```

To check the Euler product and the composition with the merged proof, run
these commands after the R1 modules have been compiled.

```sh
convergence=proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1.lean
git -C "$contribution_repo" show "$r2_revision:$convergence" > "$build_dir/MergedConvergence.lean"
lake env sh -c '
  set -e
  export LEAN_PATH="$1:$LEAN_PATH"
  lean --root="$2" -o "$1/EulerNonvanishing.olean" "$2/EulerNonvanishing.lean"
  lean --root="$1" -o "$1/MergedConvergence.olean" "$1/MergedConvergence.lean"
  lean --root="$2" "$2/EllipticNonvanishing.lean"
' _ "$build_dir" "$source_dir"
```

The audited theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
The source uses the original R2 derivative and Mellin lemmas and bypasses its
global product hypothesis.

## References

- [Original Mellin reduction by @manolosake](https://github.com/lefttosolve2/open-math-agents/pull/116113)
- [Review of the pointwise completion by @jorgy72](https://github.com/lefttosolve2/open-math-agents/issues/120573)
- [R2.H2 proof and Dirichlet coefficient bounds by @perturbedmuffin](https://github.com/lefttosolve2/open-math-agents/pull/121375)
- [Andrew Wiles, Clay Mathematics Institute problem description](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf)
- [Mellin normalization and Fricke sign, Computing Classical Modular Forms errata](https://math.mit.edu/~drew/cmfs-mf-errata.pdf)
- [Merged absolute convergence proof](https://github.com/lefttosolve2/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1.lean)
