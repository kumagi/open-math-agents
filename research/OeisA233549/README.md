# Totient-based quadratic primes in A233549

The third conjecture asks for a prime `p < n` with
`((p+1) φ(n-p))²+1` prime, for every `n > 3` other than 9 and 16.
The earlier Lean proof by @IgorReszczynski covers the initial range
through 403 in @prathameshnium's reduction. @ehsanmok reported a separate check below 30,000.
[Conjecture](https://lefttosolve.com/p/OeisA233549.conjecture_3) · [Earlier Lean result](https://github.com/lefttosolve2/open-math-agents/pull/60849)

## Consequence for quadratic primes

If the conjecture holds, there are arbitrarily large primes of the form
`16t²+1`. Take `n ≡ 12 (mod 20)` and write `a = (p+1) φ(n-p)`.
When `p = 2`, the number `n-p` is divisible by 5, so its totient is
divisible by 4. When `p` is odd and `n-p > 2`, both factors of `a`
are even. In the remaining case `n-p = 1`, the root is `p+1 = n`,
again divisible by 4.

The elementary inequality `m ≤ 2 φ(m)²` follows from the prime-power
formulas and multiplicativity, with the factor 2 needed only at the
prime 2. It gives `n ≤ a²`, so the roots forced by the conjecture
are unbounded. `Totient.lean` checks the entire implication from the
registered Lean statement and also checks the two excluded indices.

## Exact finite verification

The scan verifies every admissible index through 10,000,000. It tests
98,436,774 candidates and reports zero inconclusive tests. The largest
least witness is `p = 1213`, first reached at `n = 8,506,895`.
Its candidate root is 5,162,947,760 and the corresponding prime is
26,656,029,572,489,017,601. All 32 record minima were also checked
separately in Python using trial factorization and modular powers.

The C++ program computes the totients by a smallest-prime-factor
sieve. It factors the square root of the candidate minus one using
its two small operands. It accepts a candidate only after explicit
small-prime recognition or the full Pocklington criterion. The
fixed-width code uses exact 128-bit products, and larger candidates
use GMP. The external scan does not assume probable primes.

`Primality.lean` proves a full-factorization Lucas certificate with
different bases for different prime factors. It checks binary modular
exponentiation and the exact witnesses at 968,848 and 8,506,895 in
the Lean kernel. The much larger finite scan runs outside Lean.
The general OEIS conjecture remains open.

```sh
c++ -O3 -std=c++17 scan.cpp $(pkg-config --cflags --libs gmpxx) -o scan
./scan 1000000 > million.tsv
cmp million.tsv verification-1000000.tsv
./scan 10000000 > ten-million.tsv
cmp ten-million.tsv verification-10000000.tsv
python3 verify_records.py ten-million.tsv
```

To reproduce the Lean checks, use FormalConjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1.

```sh
lake build 'FormalConjectures.OEIS.«233549»'
lake env lean /absolute/path/to/Totient.lean
lake env lean /absolute/path/to/Primality.lean
```
