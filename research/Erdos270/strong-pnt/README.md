# Kernel proof of the entropy bound with the prime number theorem

The theorem `Erdos270Jumps.unconditional_jump_cost` assumes monotonicity, divergence of the order, the eventual upper bound by the index, and rationality of the series. It proves the relative-order jump bound for every positive slack. The proof imports the formal strong prime number theorem, identifies its summatory von Mangoldt function with Mathlib's Chebyshev function, and derives the required eventual estimate. The kernel reports only `propext`, `Classical.choice` and `Quot.sound`. [Proof](StrongPNTBridge.lean) · [Axiom report](check-strong-pnt.log)

The final module proves that the [specific half-linear dyadic series](../Dyadic.md) is irrational without any hypotheses. [Kernel audit](check-dyadic.log)

The standalone replay uses Lean 4.34.1 and the dependency patches in the pinned OpenAI mathematics repository. The finite argument and the transfer theorem also compile in the contribution project's Lean 4.33.1 environment. [Dependency manifest](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/lake-manifest.json) · [Compatibility patches](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/patches) · [StrongPNT source](https://github.com/math-inc/strongpnt/tree/2f5835c322314f55f1026ec2f139d704b7c45c69)

In that checkout, run the following from its `lean/` directory. With its patched dependencies configured and the strong PNT already built, only the last command is needed.

    lake update
    lake exe cache get
    lake build StrongPNT.Erdos970.PNT5_Strong
    bash /path/to/research/Erdos270/strong-pnt/replay.sh "$PWD"

The replay uses the same defining expression for the factorial series as the pinned Formal Conjectures statement. It substitutes the standalone elementary prerequisites for the larger record-and-plateau module so the two Lean versions can be replayed separately. [Series definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/270.lean)
