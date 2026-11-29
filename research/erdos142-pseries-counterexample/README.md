# Counterexample to the all-index p-series bound

This directory certifies a defect in hypothesis H1 of [reduction PR #51385](https://github.com/lefttosolve2/open-math-agents/pull/51385), contributed by @zangetsu787. It does not refute the reduction’s conditional implication, its summability target, or Erdős problem 142.

The hypothesis is

```text
∀ j : ℕ, r₃(4^j) / 4^j ≤ 1 / (j + 1)^2.
```

At j = 1 this forces r₃(4) ≤ 1. However, {1,2} is a subset of {1,2,3,4} with no three-term arithmetic progression, so r₃(4) ≥ 2. The universal bound is therefore false.

## Certificate

`Counterexample.lean` uses the project’s actual `Set.IsAPOfLengthFree.maxCard` definition. `Erdos142.r` is a definitional abbreviation for that function. The file imports only the AP definitions and Mathlib, not the conjectural Erdős 142 module or any reduction. Its endpoint is the negation of H1 after expanding this abbreviation. It was not checked as a registered `OMA.solution` or as a theorem importing the reduction.

The pair is proved progression-free from the exact-cardinality condition in `IsAPOfLength`. The supremum argument includes an explicit bound on all eligible finite-set cardinalities. No native decision procedure, custom axiom, or admitted proof is used. The three printed axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`.

## Reproduce

- Lean: `v4.33.1`
- formal-conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`

From the pinned formal-conjectures checkout with its dependencies available, run:

```bash
env -u GIT_CONFIG_COUNT lake env lean -DwarningAsError=true /absolute/path/to/Counterexample.lean
```

## Scope and possible repair

An eventual estimate or an estimate with a suitable multiplicative constant would not be contradicted by this finite witness. Either would require a new precise hypothesis and a corresponding comparison argument; no such quantitative theorem is proved here.

Counterexample and Lean certificate by @kumagi, with an independent source review. This is a checker artifact, not a solution submission.
