# Gallagher's prime-plus-powers lower-density theorem

Let $S_k$ be the set of natural numbers that are sums of a prime and
at most $k$ powers of two. For every $\varepsilon>0$, Lean proves
the existence of $k$ with $\underline d(S_k)\ge 1-\varepsilon$.
The theorem <code>GallagherBridge.lower_density_quantitative</code>
also proves the existence of an absolute $C\ge0$ such that
$$
\underline d(S_{k+1})\ge 1-C\frac{\log^2(2k)}{k}\qquad(k\ge1).
$$
The numerical value of the constant is existential in the analytic input.

The proof uses the formalization of Gallagher's analytic Theorem 1,
from [Primes and Powers of 2](https://doi.org/10.1007/BF01390190),
in [Steve Hubbard's goldbach-lean repository](https://github.com/sthubbar/goldbach-lean/tree/05fe86a4649a4bb2728244a8805ec6bbc822d250/entries/gallagher1975).
Its [provenance file](https://github.com/sthubbar/goldbach-lean/blob/05fe86a4649a4bb2728244a8805ec6bbc822d250/entries/gallagher1975/PORTING.md)
credits the LeanLab contributors and identifies the analytic dependencies.
The checked proof imports <code>LeanLab.Linnik.Decomp1532c.theorem1_of_leaves</code>
and its odd-exception bound.

[GallagherBridgeCore.lean](GallagherBridgeCore.lean) turns a bound
$cN$ on the number of odd exceptions into a bound $1+2cN$ on the
total number of exceptions. A represented odd integer and its successor
are both represented with the budget increased by one. The shift changes
an even exception into an odd one, with a separate allowance for zero.
The proof then takes the lower limit of the partial densities.

[GallagherNative.lean](GallagherNative.lean) composes the bridge with the
analytic theorem. Lean 4.35.0-rc3 checks both conclusions using only
<code>propext</code>, <code>Classical.choice</code> and
<code>Quot.sound</code>. [GallagherDefinitions.lean](GallagherDefinitions.lean)
checks in the pinned Lean 4.33.1 Formal Conjectures checkout that the
standalone statement is definitionally equal to the exact declaration
<code>Erdos10.erdos_10.variants.gallagher</code>.
The analytic dependency uses the newer toolchain. The bridge checks
in both versions.

## Replay the full theorem

Use the Gallagher entry at the goldbach-lean commit above.
It pins Mathlib to <code>c55e6e786f49471c72fbddbec5415808896aec1e</code>.
From its <code>entries/gallagher1975</code> directory, run these commands.

    lake exe cache get Mathlib
    lake build SolutionGallagher1975
    export LEAN_PATH=/absolute/path/to/this/research/directory
    lake env lean --root="$LEAN_PATH" -o "$LEAN_PATH/GallagherBridgeCore.olean" "$LEAN_PATH/GallagherBridgeCore.lean"
    lake env lean --root="$LEAN_PATH" "$LEAN_PATH/GallagherNative.lean"

From the pinned Formal Conjectures checkout, with the same
<code>LEAN_PATH</code>, run these commands to check definitional equality.

    lake build 'FormalConjectures.ErdosProblems.«10»'
    lake env lean --root="$LEAN_PATH" -o "$LEAN_PATH/GallagherBridgeCore.olean" "$LEAN_PATH/GallagherBridgeCore.lean"
    lake env lean --root="$LEAN_PATH" "$LEAN_PATH/GallagherDefinitions.lean"

The two versions use different compiled object formats. Compile
<code>GallagherBridgeCore.lean</code> again when switching between them.

[Axiom report for the full proof](check-gallagher-native.log) ·
[Exact statement check](check-gallagher-definitions.log)
