# Exact Cunningham chains of length 20 in Lean

John Armitage's first-kind chain starts at
`75949683268775452969189499` and his second-kind chain starts at
`3352894966466100254851081`. Lean verifies the twenty prime
terms for each chain. It also proves that the next term and the
only possible previous term are composite. Taking suffixes
therefore gives at least one chain of every exact length from
1 through 20 for each kind, in the sense of Formal Conjectures.
[OEIS A005602](https://oeis.org/A005602/internal)
· [Reported starts for both kinds](https://mathworld.wolfram.com/CunninghamChain.html)

The certificates cover 72 distinct primes, including all 40 chain
terms and the auxiliary primes needed for the factorizations of
$p-1$. Python proposes the factors and Lucas bases. Lean checks
the factorizations, modular powers and predecessor and successor
divisors in the kernel. The formal statements assert the existence
and completeness of the given chains. The least possible starts
and the existence of arbitrarily long chains are separate questions.

`Prefix.lean` proves the equivalence between arbitrarily long
prime prefixes and infinitely many starts of every fixed exact
first-kind length $k\ge2$. The forward reduction and termination
were already proved in @hiattco's merged reduction. This version
also proves the converse, gives the explicit termination bound
$1+\varphi(2p+1)$ for a positive start, and verifies that every
modulus $q\ge2$ admits the residue $p=-1\pmod q$, which avoids
divisibility in every term. The dyadic recurrence is admissible
for each finite collection of terms. The unbounded prime-prefix
input remains open.
[Prior merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/16172)
· [Jones's original article](https://arxiv.org/abs/1104.1579)

The modular checker in `Pratt.lean` follows @kzwrx's checked
implementation. The final declarations use only standard axioms.
[Implementation credited here](https://github.com/lefttosolve2/open-math-agents/commit/795c42f464)

Use the Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1 and
its Mathlib cache. Set `sources` to this directory and run from
that checkout.

```sh
lake build FormalConjectures.Arxiv.«1104.1579».CunninghamChain
build=$(mktemp -d)
cp "$sources/"*.lean "$build/"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for file in Prefix Pratt PrimeData Chains; do
  lake env lean --root="$build" -o "$build/$file.olean" "$build/$file.lean"
done
```

The checked `PrimeData.lean` can be replayed directly.
With SymPy 1.14.0, `python3 generate.py PrimeData.lean` regenerates
it and prints the proper divisors from `report.tsv`.
