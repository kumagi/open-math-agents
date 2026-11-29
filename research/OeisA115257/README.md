# No rational roots for the polynomials of A115257

Zhi-Wei Sun's [OEIS A115257 conjecture](https://oeis.org/A115257/internal) asks for irreducibility over the rationals of two families of truncated binomial series. The theorem `A115257NoRoots.no_rational_roots` excludes every rational root of both exact Formal Conjectures polynomials for every degree at least two. The theorem `irreducible_through_three` proves the conjecture in degrees one through three. The theorem `irreducible_degree_four` proves it in degree four by reduction of the two monic reciprocals modulo 13. The finite check exhausts the possible roots and quadratic factorizations over that field.

The proof follows the coefficient-ratio argument of [@LDJAI, Left to Solve note #71465](https://lefttosolve.com/p/OeisA115257.conjecture). Both families have positive integral coefficients and constant coefficient one. By the rational-root theorem and positivity at nonnegative inputs, any rational root has the form `-1/r` for a positive integer `r`.

In even degree the scaled coefficients are convex, which makes the alternating sum strictly positive. In odd degree the scaled coefficients decrease when `r ≥ 16`, so pairs of consecutive terms give a positive sum. For `1 ≤ r ≤ 15`, the file checks all odd degrees from 3 through 191 by integer Horner evaluation. The value at degree 191 is negative, and the coefficient ratios from index 192 onward are strictly greater than 15. Each subsequent pair of terms decreases the sum.

The application to the exact polynomials includes their integral lifts and degree calculations. The open cases for irreducibility can still have factors of higher degree. Lean reports only `propext`, `Classical.choice`, and `Quot.sound`.

The theorem `irreducible_at_power_of_two` proves both exact polynomials irreducible in every degree `2^j`, with `j ≥ 0`. It formalizes the power-of-two approach of note #71465. A comparison modulo 4 forces hypothetical monic factors of the reciprocal to have equal degrees. The binary valuation formulas give the exact coefficient hypotheses. For the second family, an odd-index coefficient of a square over the two-element field contradicts the product equation. For the first family, writing the low-degree part of a factor as its odd constant plus an even-coefficient polynomial shows that a square has the required vanishing modulo 4. Reducing the resulting product modulo 2 again contradicts an odd-index coefficient. The other higher-degree cases remain open.

In the project's pinned Lean 4.33.1 and Formal Conjectures environment, run

```sh
lake build 'FormalConjectures.OEIS.«115257»'
lake env lean /absolute/path/to/research/OeisA115257/NoRoots.lean
```
