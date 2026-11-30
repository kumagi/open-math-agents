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
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$2" "$2/RightCompletion.lean"' _ "$build_dir" "$source_dir"
```

The audited theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
The source uses the original R2 derivative and Mellin lemmas and bypasses its
global product hypothesis.

## References

- [Original Mellin reduction by @manolosake](https://github.com/lefttosolve2/open-math-agents/pull/116113)
- [Review of the pointwise completion by @jorgy72](https://github.com/lefttosolve2/open-math-agents/issues/120573)
- [R2.H2 proof and Dirichlet coefficient bounds by @perturbedmuffin](https://github.com/lefttosolve2/open-math-agents/pull/121375)
- [Andrew Wiles, Clay Mathematics Institute problem description](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf)
