# Coloring and weighting the signed open-boundary TASEP

For the signed-word chain in [Mandelshtam and Valencia-Porras, Definition 2.6 and Remark 2.7](https://arxiv.org/html/2607.24637v1#S2.SS1.SSS2), the left update replaces an entry by its absolute value, the right update by minus its absolute value, and each bulk update sorts its adjacent pair.

- `characterize_colorings` shows that coordinatewise maps commute with every update on all signed words exactly when their letter map is monotone and odd. The proof of necessity uses just two sites. `stationary_pushforward` gives the stationary marginal for all boundary rates. This includes threshold colorings of species, related to the lumpings of [Aas, Ayyer, Linusson, and Potka, §5](https://arxiv.org/abs/2004.13399).
- `stationary_lift` proves a weighted generator transfer. Arcs whose endpoints have the same projection contribute zero to the generator on projected observables. A matching of the visible arc at each clock gives the result with independent rates for the clocks. Properties (A) and (B) in the proof of [Theorem 4.17](https://arxiv.org/html/2607.24637v1#S4.SS3) supply this matching for the type C crystal chain. Thus one can assign rates alpha to the color-0 arcs, beta to the color-n arcs, and 1 to bulk arcs. The [Markov chain tree theorem](https://people.eecs.berkeley.edu/~ananth/1987-1989/MC_TreeTheorem.pdf) then gives a directed-tree formula on the queue graph for any positive alpha and beta. Modeling the crystal operators in Lean and finding local queue weights are separate mathematical tasks.
- `rankTwo_balance` verifies positive polynomial weights for the two-site chain with species profile (2,1). All eight equations hold symbolically. `rankTwo_normalization` factors the normalizing polynomial as
  `(alpha^2 + beta^2 + alpha*beta + alpha*beta*(alpha+beta)) * (2*alpha*beta+alpha+beta)`.
  The polynomial before normalization sums to 20 at unit rates.

The first two results apply to arbitrary rank. The explicit polynomials are for the displayed profile. A formula with local higher-rank multiline-queue weights for arbitrary boundary parameters remains open in the cited paper.

In the project's pinned Lean 4.33.1 and Mathlib environment, run

```sh
lake env lean /absolute/path/to/research/arxiv-2607.24637/Coloring.lean
```
