# An eight-triangle obstruction to cylinder-shear connectedness

Conjecture 1.4 of Delecroix and Legrand-Duchesne, [arXiv:2501.15978v1](https://arxiv.org/html/2501.15978v1#S1), compares reachability by cylinder shears with membership in the same connected component of the differential stratum. The profile `([1,1,6], 2)` gives a counterexample to that comparison.

Use labels 0 through 7, and give each permutation by its list of images. In red, green, blue order, the two triples are

```text
S = (10543276, 23016745, 04561237)
T = (10452376, 23016745, 03217654)
```

The triples consist of involutions and each acts transitively. Each has two fixed points in total across the three involutions. Their red-green-blue composite permutations each have cycle lengths 1, 1 and 6. These are the profile data of §2.1. Equation (2) gives genus one, since `(1−2)+(1−2)+(6−2)−2 = 0`. The simple folds prohibit the Abelian bipartition. Section 2.3 therefore sends both triples to the stratum Q(4,−1,−1,−1,−1). This genus-one stratum is connected by [Lanneau, Theorem 1.2, precise statement on PDF p. 7](https://arxiv.org/pdf/math/0506136#page=7).

The 36 triples in `orbit.txt` describe a set of isomorphism classes containing S. The verifier checks for each representative, each ordered pair of distinct colors, and each component of the subgraph of those colors that the shear is isomorphic to another representative. It verifies the product formula from §2.2, including the inverse move, and checks each representative against T. For a color-preserving isomorphism, the image of triangle 0 forces every other label image by following edges. The verifier tries all eight choices. Relabeling commutes with every move, so these checks exclude T from any sequence starting at S. A move along a union of components factors into moves supported on the disjoint components. The finite check also includes the two diagonal directions.

Run the certificate with Python 3 and its standard library.

```sh
python3 verify.py
```

Expected output

```text
Verified 36 representatives, 348 transitions, and target exclusion.
```

## Lean certificate

`Obstruction.lean` checks the permutation profile data and proves
`SquareTiledObstruction.obstruction`: no sequence of the stated moves and
simultaneous relabelings takes S to T. The checker tests candidate cylinder
membership using alternating walks, verifies each transition's relabeling,
and then uses induction on arbitrary move sequences. The five-color word
red, green, blue, red, blue has exactly one fixed label at T and either zero
or two at every certificate representative. This excludes T up to relabeling.

In the project's pinned Lean 4.33.1 and Mathlib environment, run this command.

```sh
lake env lean /absolute/path/to/research/arxiv-2501.15978/Obstruction.lean
```

The file reports the axioms of the profile and obstruction theorems.
The use of the quadratic differential stratum and its connectedness is the
mathematical argument given above.
