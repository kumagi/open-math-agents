# A kernel-checked twelve-point orchard benchmark

This formalizes the integer configuration supplied by @MacChan1203 in
[Left to Solve note #266900](https://lefttosolve.com/p/Erdos101.erdos_101).
The point configuration and finite-case mathematical observation are prior work;
this contribution supplies Lean certificates and bridges to the actual geometric definitions.

## Proven statements

`OrchardTwelve.finite_benchmark_exact` proves the existence of a finite set `S` in the real plane with:

- `S.ncard = 12`;
- `EuclideanGeometry.NonCollinearFor 5 S`;
- `(EuclideanGeometry.linesWithPointsFor 4 S).ncard = 7`;
- `(EuclideanGeometry.linesWithPointsFor 2 S).ncard = 24`;
- `(EuclideanGeometry.linesWithPointsFor 3 S).ncard = 0`.

The underlying integer determinant computation additionally verifies distinct points,
at most four indices in every distinct-pair incidence mask, exactly seven size-four masks,
24 size-two masks, and 31 distinct masks in total.
The completeness theorem `OrchardTwelve.geometric_count` identifies the mask count
with the actual affine-line count for every multiplicity. The geometric conclusions
above are therefore **exact counts for this configuration**, not just lower bounds.
The earlier, weaker `finite_benchmark` theorem is retained.

This is **not** a proof of the optimal upper bound for all twelve-point sets,
and **not** a proof or refutation of the asymptotic Erdős101 conjecture.
No open-problem theorem is invoked. This research file is not an `OMA.solution` submission.

## Reproduce

Use Lean `v4.33.1` and formal-conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its pinned dependencies.
From that formal-conjectures checkout:

```sh
lake env lean -DwarningAsError=true /absolute/path/to/Benchmark.lean
```

The file uses kernel-reduced `decide`, not `native_decide`. The final theorem’s
printed axiom list is only `propext`, `Classical.choice`, and `Quot.sound`.
There are no `sorry`, custom axioms, or dependencies on a conjectural proof.

The generic intermediate lemmas connect determinant fibers to no-five-collinearity
and establish a bijection between a complete family of distinct index masks and
the actual determined affine lines.
