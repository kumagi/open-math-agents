# Prime-indexed shifts in A238585

Write `P(j)` for the `j`th prime, indexed from one. The fourth formal
conjecture asks for a prime index `p < n` with `P(p)+P(n)+1` prime for
every `n > 3`. The cube-root sieve reduction and the verification through
index 200,000 were contributed by @Pixelstorm44. [Conjecture](https://lefttosolve.com/p/OeisA238585.conjecture_4) · [R1](https://github.com/lefttosolve2/open-math-agents/pull/25188)

## Fixed witness bounds fail

Given any finite set of positive shifts `S`, choose distinct primes
`d_s > s`. The Chinese remainder theorem gives a class `z` modulo
`M = ∏ d_s` with `z ≡ d_s-s (mod d_s)` for every `s`. Each residue is
strictly between zero and its prime modulus. Thus `gcd(z,M)=1).
Dirichlet's theorem gives arbitrarily large primes `q` in this class.
For `q > max d_s`, every `q+s` has the proper divisor `d_s`.

Apply this to every shift `P(p)+1` with `p ≤ B` for a fixed bound `B`.
There are arbitrarily large indices `n` with no eligible witness at
or below `B`. Lean also verifies that the sum of `log(q)/q` over the
offending primes diverges. The unrestricted conjecture remains open.

## Exact finite verification

The segmented sieve verified every target index from 4 through
1,000,000,000 inclusive and tested 10,891,155,690 candidate shifts.
The largest least witness was `p = 2339`, first reached at
`n = 295,838,243`. At that index `P(n) = 6,367,325,443`,
`P(p) = 20,759`, and their sum plus one is `6,367,346,203`.
Direct trial division independently confirms the primality of the
two large primes and that all earlier eligible shifts are composite.

The unsegmented sieve independently verified the first 100,000,000
indices. Its records and candidate counts agree byte for byte with
the segmented sieve on that range.

The first program sieves all odd numbers up to twice the supplied
prime bound and stores the first 100,000,000 primes. The second builds
the candidate shifts by direct trial division, sieves one block at
a time, and counts the target primes through 22,801,763,489 for the
larger range. The second program needs only the final prime and a
candidate bound as inputs. Record rows have the target index, target
prime, least eligible witness on that row, its indexed prime, and
the sum plus one.

```sh
c++ -std=c++17 -O3 scan.cpp -o scan
c++ -std=c++17 -O3 verify_segmented.cpp -o verify_segmented
./scan 100000000 2100000000 > scan.tsv
./verify_segmented 100000000 2038074743 1867 > segmented.tsv
cmp scan.tsv segmented.tsv
cmp scan.tsv verification-100000000.tsv
./verify_segmented 1000000000 22801763489 10000 > billion.tsv
cmp billion.tsv verification-1000000000.tsv
```

The finite scans use exact integer operations outside Lean. To
check the unbounded obstruction, run
`lake env lean /absolute/path/to/Shifts.lean` in FormalConjectures
at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1.
