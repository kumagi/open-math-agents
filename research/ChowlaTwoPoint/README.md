# From ordinary to logarithmic two-point Chowla

`AbelTransfer.lean` proves that for any real sequence a zero limit of the
Cesàro means implies a zero limit of the logarithmically weighted means. It
uses Mathlib's summation by parts and harmonic-number estimates. It also
proves the implication from a power-of-logarithm saving for the unweighted
partial sums.

`FromOpenAI.lean` specializes the ordinary affine bound to the pair of forms
`n` and `n + a`. This yields exactly the inclusive sum and normalization in
[Left to Solve's logarithmic two-point theorem](https://lefttosolve.com/p/ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point).
The analytic estimate is supplied by the released theorem
[`OAI.OrdinaryTwoPointCorrelations.liouville_log_saving`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/TwoPointCorrelations/FinalMain.lean).
The logarithmically averaged result was originally proved by Tao in 2016.
[Tao, Forum of Mathematics, Pi](https://doi.org/10.1017/fmp.2016.6).

The transfer and the specialization against the exact released definitions
were kernel-checked on the desk's pinned Mathlib. A separate Lean 4.34.1
build of the released library also checked `ChowlaAbel.logarithmic_two_point`
end to end. Both the original ordinary bound and the resulting logarithmic
theorem depend only on `propext`, `Classical.choice`, and `Quot.sound`.
The desk's single-file verifier uses Lean 4.33.1 and permits only the
catalogued Formal Conjectures and Mathlib imports, so the end-to-end proof
is distributed as a research artifact.

To check the Mathlib transfer from a Mathlib workspace, run
`lake env lean /absolute/path/to/AbelTransfer.lean`. To check the integration,
build `OAI.NumberTheory.TwoPointCorrelations.FinalMain` in the `lean/`
workspace of the pinned OpenAI Math commit above, following its setup. Copy
both proof files into a scratch copy of that workspace and run the following.

```sh
lake env lean -o .lake/build/lib/lean/AbelTransfer.olean AbelTransfer.lean
lake env lean FromOpenAI.lean
```
