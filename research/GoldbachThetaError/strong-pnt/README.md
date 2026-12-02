# Unconditional asymptotic form of the scalar Chebyshev error

With the same cutoff and coprime weight $W(n)$ as in the [scalar reduction](../README.md), for every fixed nonnegative integer $k$ one has
$$
\frac{|\vartheta(n)-n|\,W(n)(\log n)^k}{n}\longrightarrow 0
\quad(n\to\infty,\ n\text{ even}).
$$
The corresponding limit also holds on all integer arguments with the odd-modulus majorant in place of $W$. Both results have kernel proofs with standard axioms. They imply the target inequality for all sufficiently large even integers, with an unspecified threshold. The separate finite certificates cover the explicit interval ending at five million. The published BKLNW table gives a threshold for the intervening range in the written proof. [Scalar limit](ScalarDecay.lean) · [Axiom report](axioms.txt)

The proof uses the formal strong prime number theorem for $\psi$. Mathlib bounds $\psi(x)-\vartheta(x)$ by a constant times $\sqrt{x}$. For any fixed $k$, both resulting error terms divided by $x$ tend to zero after multiplication by $(\log x)^k$. The odd inverse-totient bound gives $W(n)\le (\log n)^2/4$ for large even $n$, so the estimate follows by applying theta decay at power $k+2$. [Theta decay](ThetaDecay.lean) · [Elementary totient estimate](../OddTotients.lean)

For a replay, use Lean 4.34.1 and the patched dependencies in the pinned OpenAI mathematics checkout. From that checkout's `lean` directory, configure the dependencies with `lake update`, fetch the Mathlib cache with `lake exe cache get`, and build `StrongPNT.Erdos970.PNT5_Strong`. Then run:

    bash /path/to/research/GoldbachThetaError/strong-pnt/replay.sh "$PWD"

[Dependency manifest](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/lake-manifest.json) · [Compatibility patches](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/patches) · [StrongPNT](https://github.com/math-inc/strongpnt/tree/2f5835c322314f55f1026ec2f139d704b7c45c69)
