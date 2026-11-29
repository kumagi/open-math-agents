# Edge coloring when the larger edges are intervals

Let a linear hypergraph have (n>0) vertices and edges of size at least
2. Suppose its edges of size at least 3 are intervals in a common
ordering of the vertices. Then it has an edge coloring with (n) colors.
The edges of size 2 can be arbitrary subject to linearity.

Number the vertices from 0 to (n-1). Give a 2-edge the sum of its two
labels modulo (n), and give a larger edge the sum of its interval
endpoints. Sharing a point makes two 2-edge colors distinct by
cancellation. An edge of size 2 meeting an interval can have its color
only if its other point is the reflection of their shared point, which
would put both points in the interval. Two intersecting larger intervals
share a single endpoint by linearity. Their colors are distinct by
cancellation of that endpoint.

`IntervalColoring.lean` proves `color_of_intervals` and constructs the
required ordering automatically in `color` if the larger edges are
pairwise disjoint. Both proofs use the desk's three standard Lean axioms.
They apply to the indicated special cases of [the intermediate-line
step of Erdős #19](https://lefttosolve.com/p/Erdos19.erdos_19.variants.large_n.R1.H2.R1.H2).
The general sufficiently-large-(n) theorem was proved by Kang, Kelly,
Kühn, Methuku, and Osthus. [Annals of Mathematics](https://doi.org/10.4007/annals.2023.198.2.2).

Check from the pinned Mathlib workspace with the following command.

```sh
lake env lean /absolute/path/to/IntervalColoring.lean
```
