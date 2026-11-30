# Square-valued indices of A113257

For [OEIS A113257](https://oeis.org/A113257), an exact modular search
excludes every index from 2 through `2^42 = 4,398,046,511,104` inclusive.
The first square after 1 and its existence remain open.

The `square-scan.tsv` file records 24 adjacent intervals with exclusive
upper endpoints. The columns after the interval endpoints are the largest
tested prime, the candidate count after the initial wheel, the count
after all primes through 37, and the final count. Across all intervals
the wheel admitted 137,081,968,957 indices. Of these, 1,471,076,306 passed
through 37 and zero passed all the tests through 211. The Python checker
independently reproduces every initial wheel count from direct modular
power sums on the small periods.

## Modular tests

The modulo-16 test allows indices in the classes
`0, 1, 7, 8, 10, 17, 26, 31` modulo 32. For even (n=2k), the sum
modulo 16 is (k+(2k)^2). Odd bases contribute 1, the last even base
contributes ((2k)^2), and the other even bases contribute 0. For odd
(n=2k+1), the sum modulo 16 is the sum of the first (k+1) odd squares.
The odd squares repeat with period four and their sum over that period
is 20, so increasing (n) by 32 preserves the residue.
`Mod16.lean` is the checked proof by @siddsg7 from desk notes #548695
and #548708. The earlier baseline of exclusion through (2^{32}-1)
was established by @siddsg7 in #547889. [Left to Solve square-value desk](https://lefttosolve.com/p/OeisA113257.conjecture2)

For each odd prime (p), write (L=p(p-1)). The affine shift changes
(a(n)) by (-C) modulo (p) when (n) increases by (L), where
(C) counts the (e) modulo (p-1) for which (p-1mid 2e^2).
The search precomputes the first (L) residues in two orders and
compares each entry. The first evaluation sums in increasing order of
(d=n+1-b) for each (n) modulo (p). The second sums in increasing
order of the base (b) for each (n) modulo (p-1). It then fills
the (p) blocks of the full period (pL) by the affine identity.
The wheel combines the modulo-16 test and the tests at 3, 5, 7, and 11
over their common period 42,688,800, and the search checks the remaining
primes until the first nonsquare residue. The affine identity is due to
@Cortexyn in note #38886. [Left to Solve prime-value desk](https://lefttosolve.com/p/OeisA113257.conjecture1)

The Lean theorem `residue_count` proves an exact product formula for
arbitrary prescribed sets of residues at finitely many primes.
`square_compatible_count` specializes it to the ((p+1)/2) squares
modulo each odd prime. `squareIndexCount_le_of_primes` controls the
count below any cutoff including an incomplete period, and
`square_density_zero` gives natural density zero. The Lean theorems
cover the congruence identities and the asymptotic claim. The bounded
interval is checked by the C++ search and the independent Python recount.

## Quantitative sparsity

The Lean theorem `squareIndexCount_le_exp_saving` proves that the count
of square-valued indices below $N$, for $N\ge64^{64}$, is at most
$$
3N\exp\left(-\frac{\log N}{180\log\log N}\right).
$$
The proof combines the exact finite square sieve with Chebyshev's lower
bound for the number of primes and the period bound $64^M$ for primes up
to $M=\lfloor\log_{64} N\rfloor$. Desk note #547889 gives a sharper
ordinary proof using the prime number theorem and the least common
multiple of the periods. [Left to Solve square-value desk](https://lefttosolve.com/p/OeisA113257.conjecture2)

The Lean theorem `eventually_uniform_modulus` proves that each residue
modulo a positive integer $m$ occurs equally often in each sufficiently
late full period. `residuePeriod_preserves` checks the period itself.
The proof extends the affine identity to prime powers and combines them
by the Chinese remainder theorem. [PrimePowers.md](PrimePowers.md)

## Reproduction

Use Lean 4.33.1 and the pinned Formal Conjectures checkout identified
in [README.md](README.md) to check `Sieve.lean` and `Mod16.lean`.
The search and initial wheel recount run independently of Lean.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror square-wheel.cpp -o square-wheel
while IFS="$(printf '\t')" read -r tag lo hi cutoff wheel after37 survivors; do
  ./square-wheel "$lo" "$hi" "$cutoff" | tail -n 1
done < square-scan.tsv > rerun.tsv
cmp square-scan.tsv rerun.tsv
python3 check-square-wheel-counts.py rerun.tsv
```
