# A113257 prime-valued indices

For the sequence `a` defined in [OEIS A113257](https://oeis.org/A113257), the
prime-valued indices have natural density zero. Given a prime `p`, an index
`n`, and an integer `step` coprime to `p`, the `p` values at indices
`n + j * step * p * (p - 1)` assume each residue modulo `p` exactly once.
For any finite set of primes, the fraction passing the divisibility tests
in a full common period is the product of `1 - 1/p` over the set.

In `Sieve.lean`, the theorems `unique_phase`, `sieve_count`, and
`prime_density_zero` formalize the argument from [Cortexyn’s desk note
#38886](https://lefttosolve.com/p/OeisA113257.conjecture1).
`not_prime_checked` verifies 390 of the 398 indices from 3 through 400. It
uses 386 proper divisors at most 11813441 and base-two Fermat witnesses at
indices 57, 106, 118, and 137. This includes every index from 3 to 216. The remaining indices for this certificate are
`217, 221, 266, 282, 330, 334, 358, 397`.
The earlier notes #38886 and #57686 give exact external Fermat tests through
index 320. This package independently reproduces the four remaining
witnesses through 320 and adds the witnesses at 330, 334, 358, and 397,
recorded in `fermat-gmp.tsv`. Together with the Lean-checked results, these
exact GMP computations exclude every index from 3 through 400.
The theorem `not_prime_extra` excludes 96 of the 100 indices from 401
through 500 by kernel-checked proper divisors. The base-two Fermat
test at 406 gives another witness. A segmented search found the proper
divisors 6,328,815,457 at 430 and 2,301,891,959 at 498, checked in Lean
by `not_prime_430` and `not_prime_498`. The base-two Fermat test at
index 493 completes the computational compositeness verification
for all 498 indices from 3 through 500. There are 484 proper divisor
certificates and 14 Fermat cases, four of them kernel-checked.

[FiniteExtension.lean](FiniteExtension.lean) proves that 195 of the 200
terms at indices 501 through 700 are composite by exact proper-divisor
certificates. The theorem `A113257Extension.not_prime_extension_except_five`
lists the five remaining indices, 510, 606, 609, 637 and 678.
The complete positive results are recorded in [finite-extension.tsv](finite-extension.tsv).
The two larger divisors are 85,036,321 at index 653 and 111,509,771 at
index 694. Python modular exponentiation independently checks all 195
certificate rows against the defining sum.

The base-two Fermat test also proves that the term at index 510 is
composite. The least nonnegative residue of $2^{a(510)-1}$ modulo
$a(510)$ is congruent to 697,318,581 modulo 1,000,000,007.
An independent Python summation matches the 2,404,536-bit input and
its residue 379,914,787. Combining this result with the proper
divisors above gives a contiguous computational verification
of compositeness from index 3 through 605. In the interval from
501 through 700 the remaining indices are 606, 609, 637 and 678.

    ./check-fermat 510 | diff -u fermat-510.tsv -

[Input fingerprint](term-510.tsv) · [Fermat test output](fermat-510.tsv)

[FiniteNextExtension.lean](FiniteNextExtension.lean) proves compositeness
at 293 of the 300 indices from 701 through 1000, using proper divisors
that are also independently checked by Python modular exponentiation.
The seven remaining indices are 793, 857, 893, 901, 905, 965 and 969.
The scan to 11,813,441 found 292 divisors. A separate pass to 300,000,000
found divisor 78,614,117 at index 833. The positive results are in
[finite-next-extension.tsv](finite-next-extension.tsv).

The segmented search processed all 438,800,186 primes in
$(3\cdot10^8,10^{10}]$. A separate pass for index 493 processed all
37,152,859,507 primes in $(10^{10},10\cdot10^{11}]$ and found no divisor.
The sixty-two subinterval totals agree with independent quotient-summation counts in
`prime-count-endpoints.tsv`. The two factors and the scan totals appear in
`factor-scan.tsv`.

In Lean, `squarefree_divisor_count_remainder` proves that for every
positive squarefree $d$, the count of indices $n<N$ with $d\mid a(n)$
differs from $N/d$ by at most $d^2$. The Selberg-weight argument then
gives `primeCount_le_selbergLevel_moment`, with error bounded by the
square of the second moment of the sieve divisors.
The theorem `primeCount_le_seven_log` proves $P(N)\le7N/\log N$ for $N\ge2$.
For every $\varepsilon>0$, `primeCount_eventually_le_six_add` proves
$P(N)\le(6+\varepsilon)N/\log N$ for all sufficiently large $N$. See
[Quantitative.md](Quantitative.md) for the proof in ordinary mathematical notation.

The interval form counts prime terms at indices $m\le n<m+N$.
For each $\varepsilon>0$, the bound $(6+\varepsilon)N/\log N$ holds
for every starting point $m$ once $N$ is sufficiently large, with a
single threshold independent of $m$. The finite bound with cutoff
$z$ has no small-prime exception term when $m\ge z+1$.

The term at 406 has 1,439,750 bits. Independent construction by summing
the integer powers in Python gives SHA-256
`699d7be994f2a8fdc0be5f6342dbb61e446b921091e7c87b6a9281684a2be062`
for the minimal unsigned big-endian encoding, and remainder 688057436
modulo 1000000007. The full GMP Fermat remainder reduces to 68130543
modulo 1000000007, which rules out a full remainder of one.
At index 493, the 670,809-digit term has 2,228,379 bits and reduces
to 686598728 modulo 1000000007. The least nonnegative remainder of
2^(a(493)-1) modulo the full term reduces to 963888648 modulo
1000000007. This differs from the reduction of one, so Fermat's
little theorem proves that a(493) is composite. This modular
exponentiation used GMP and the independent Python construction
of the input matches its length, modular fingerprint and SHA-256.
The divisor search continues, and the existence and value of the
next prime term remain open.

`verify-finite.py` checks coverage, every proper divisor by a direct
modular sum, and the independent input digest for index 493. The GMP
replay is needed to reconstruct the large Fermat remainder.

## Composite blocks

The theorem `shifted_count` gives the exact number of matches in one
full period for arbitrary prescribed residues, with an independent index
offset for each tested prime. When a new largest prime is added, the
product of the earlier prime periods is coprime to it. The affine
shift then chooses exactly one phase for the new residue while preserving
all earlier conditions.

The theorem `composite_blocks_from_primes` assigns distinct primes to
successive offsets and prescribes residue zero. For any requested length
$k$, there are a period $T>0$ and a start $n$ with $T\le n<2T$ such that
all $k$ consecutive values at every start $n+jT$ are composite. Shifting
the first period's solution by $T$ ensures every assigned prime is a proper
divisor. `composite_blocks` supplies the required primes for every $k$.

For example, a block of length 10 starts at
$54{,}572{,}639{,}190{,}472{,}642{,}704{,}763{,}132{,}848$
and recurs every $42{,}772{,}344{,}908{,}685{,}304{,}430{,}149{,}632{,}000$
indices. The script constructs the start by successive affine phases and
verifies each proper divisor by a direct modular sum within its full period.

```sh
python3 construct-block.py 10
```

## Every modulus

The affine shift extends to modulus $p^r$, with a nonzero change in
the last base-$p$ digit. Induction on $r$ gives exactly one phase
for every residue. Combining the prime powers shows that A113257 is
eventually periodic and exactly uniform modulo every positive integer.
[Proof and discrepancy bound](PrimePowers.md)

Lean checks the shift in prime_power_shift and its phase permutation in
unique_prime_power_phase. The theorem power_count gives the joint count
with separate offsets for each prime power, and modulus_count proves
exact uniformity for any positive modulus. The theorem modulusPeriod_eq
expresses the period length as the modulus times the common count.
The theorem modulus_count_remainder gives a uniform discrepancy bound
of the largest prime exponent plus the square of the product of the
distinct primes of the modulus.
Direct modular sums check
333 instances of the affine shift, 32 complete prime-power phase
permutations and four complete composite-modulus periods.

```sh
python3 verify-prime-powers.py
```

## Checking

Use the project's pinned `formal-conjectures` commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Lean 4.33.1. From that
checkout, with its Mathlib cache, run the following commands.

```sh
lake build 'FormalConjectures.OEIS.«113257»'
lake env lean -DmaxRecDepth=800000 /absolute/path/to/research/OeisA113257/Sieve.lean
```

The C++ programs independently generate the input divisors or check Fermat
witnesses with GMP. `search-factors` outputs index, divisor (zero if the
bounded search found none), and term bit length. `check-fermat` takes indices
as arguments and outputs the index, a flag indicating a violation of Fermat's
test, and the least nonnegative remainder and term reduced modulo
1000000007. It computes the power modulo the full term before applying this
last reduction. `fermat-prefix.cpp` generates the split exponentiation
certificates in hexadecimal for the witnesses at 118 and 137.

```sh
c++ -O3 -std=c++17 search-factors.cpp -lgmpxx -lgmp -o search-factors
./search-factors 500 11813441
c++ -O3 -std=c++17 check-fermat.cpp -lgmpxx -lgmp -o check-fermat
./check-fermat 57 106
./check-fermat 217 221 266 282 330 334 358 397 406
./check-fermat 493
python3 verify-finite.py finite-factors.tsv fermat-gmp.tsv term-493-check.tsv
c++ -O3 -std=c++17 fermat-prefix.cpp -lgmpxx -lgmp -o fermat-prefix
./fermat-prefix 118 2659
./fermat-prefix 137 3762
```

The segmented search uses an exclusive lower endpoint and an inclusive
upper endpoint. It takes the gcd of each unresolved term with the
product of the primes in each block, then checks each reported factor
against the term itself.

```sh
c++ -O3 -std=c++17 scan-segmented.cpp -lgmpxx -lgmp -o scan-segmented
./scan-segmented 300000000 1000000000 430 493 498
./scan-segmented 1000000000 4000000000 430 493 498
./scan-segmented 4000000000 7000000000 430 493 498
./scan-segmented 7000000000 10000000000 430 493 498
./scan-segmented 10000000000 20000000000 493
./scan-segmented 20000000000 30000000000 493
./scan-segmented 30000000000 40000000000 493
./scan-segmented 40000000000 50000000000 493
./scan-segmented 50000000000 60000000000 493
./scan-segmented 60000000000 70000000000 493
./scan-segmented 70000000000 80000000000 493
./scan-segmented 80000000000 90000000000 493
./scan-segmented 90000000000 100000000000 493
./scan-segmented 100000000000 110000000000 493
./scan-segmented 110000000000 120000000000 493
./scan-segmented 120000000000 130000000000 493
./scan-segmented 130000000000 140000000000 493
./scan-segmented 140000000000 150000000000 493
./scan-segmented 150000000000 160000000000 493
./scan-segmented 160000000000 170000000000 493
./scan-segmented 170000000000 180000000000 493
./scan-segmented 180000000000 190000000000 493
./scan-segmented 190000000000 200000000000 493
./scan-segmented 200000000000 210000000000 493
./scan-segmented 210000000000 220000000000 493
./scan-segmented 220000000000 230000000000 493
./scan-segmented 230000000000 240000000000 493
./scan-segmented 240000000000 250000000000 493
./scan-segmented 250000000000 260000000000 493
./scan-segmented 260000000000 270000000000 493
./scan-segmented 270000000000 280000000000 493
./scan-segmented 280000000000 290000000000 493
./scan-segmented 290000000000 300000000000 493
./scan-segmented 300000000000 310000000000 493
./scan-segmented 310000000000 320000000000 493
./scan-segmented 320000000000 330000000000 493
./scan-segmented 330000000000 340000000000 493
./scan-segmented 340000000000 350000000000 493
./scan-segmented 350000000000 360000000000 493
./scan-segmented 360000000000 370000000000 493
./scan-segmented 370000000000 380000000000 493
./scan-segmented 380000000000 390000000000 493
./scan-segmented 390000000000 400000000000 493
./scan-segmented 400000000000 410000000000 493
./scan-segmented 410000000000 420000000000 493
./scan-segmented 420000000000 430000000000 493
./scan-segmented 430000000000 440000000000 493
./scan-segmented 440000000000 450000000000 493
./scan-segmented 450000000000 460000000000 493
./scan-segmented 460000000000 470000000000 493
./scan-segmented 470000000000 480000000000 493
./scan-segmented 480000000000 490000000000 493
./scan-segmented 490000000000 500000000000 493
./scan-segmented 500000000000 510000000000 493
./scan-segmented 510000000000 520000000000 493
./scan-segmented 520000000000 530000000000 493
./scan-segmented 530000000000 540000000000 493
./scan-segmented 540000000000 550000000000 493
./scan-segmented 550000000000 560000000000 493
./scan-segmented 560000000000 570000000000 493
./scan-segmented 570000000000 580000000000 493
./scan-segmented 580000000000 590000000000 493
./scan-segmented 590000000000 600000000000 493
./scan-segmented 600000000000 610000000000 493
./scan-segmented 610000000000 620000000000 493
./scan-segmented 620000000000 630000000000 493
./scan-segmented 630000000000 640000000000 493
./scan-segmented 640000000000 650000000000 493
./scan-segmented 650000000000 660000000000 493
./scan-segmented 660000000000 670000000000 493
./scan-segmented 670000000000 680000000000 493
./scan-segmented 680000000000 690000000000 493
./scan-segmented 690000000000 700000000000 493
./scan-segmented 700000000000 710000000000 493
./scan-segmented 710000000000 720000000000 493
./scan-segmented 720000000000 730000000000 493
./scan-segmented 730000000000 740000000000 493
./scan-segmented 740000000000 750000000000 493
./scan-segmented 750000000000 760000000000 493
./scan-segmented 760000000000 770000000000 493
./scan-segmented 770000000000 780000000000 493
./scan-segmented 780000000000 790000000000 493
./scan-segmented 790000000000 800000000000 493
./scan-segmented 800000000000 810000000000 493
./scan-segmented 810000000000 820000000000 493
./scan-segmented 820000000000 830000000000 493
./scan-segmented 830000000000 840000000000 493
./scan-segmented 840000000000 850000000000 493
./scan-segmented 850000000000 860000000000 493
./scan-segmented 860000000000 870000000000 493
./scan-segmented 870000000000 880000000000 493
./scan-segmented 880000000000 890000000000 493
./scan-segmented 890000000000 900000000000 493
./scan-segmented 900000000000 910000000000 493
./scan-segmented 910000000000 920000000000 493
./scan-segmented 920000000000 930000000000 493
./scan-segmented 930000000000 940000000000 493
./scan-segmented 940000000000 950000000000 493
./scan-segmented 950000000000 960000000000 493
./scan-segmented 960000000000 970000000000 493
./scan-segmented 970000000000 980000000000 493
./scan-segmented 980000000000 990000000000 493
./scan-segmented 990000000000 1000000000000 493
python3 prime-count-check.py 300000000 1000000000 4000000000 7000000000 10000000000 20000000000 30000000000 40000000000 50000000000 60000000000 70000000000 80000000000 90000000000 100000000000 110000000000 120000000000 130000000000 140000000000 150000000000 160000000000 170000000000 180000000000 190000000000 200000000000 210000000000 220000000000 230000000000 240000000000 250000000000 260000000000 270000000000 280000000000 290000000000 300000000000 310000000000 320000000000 330000000000 340000000000 350000000000 360000000000 370000000000 380000000000 390000000000 400000000000 410000000000 420000000000 430000000000 440000000000 450000000000 460000000000 470000000000 480000000000 490000000000 500000000000 510000000000 520000000000 530000000000 540000000000 550000000000 560000000000 570000000000 580000000000 590000000000 600000000000 610000000000 620000000000 630000000000 640000000000 650000000000 660000000000 670000000000 680000000000 690000000000 700000000000 710000000000 720000000000 730000000000 740000000000 750000000000 760000000000 770000000000 780000000000 790000000000 800000000000 810000000000 820000000000 830000000000 840000000000 850000000000 860000000000 870000000000 880000000000 890000000000 900000000000 910000000000 920000000000 930000000000 940000000000 950000000000 960000000000 970000000000 980000000000 990000000000 1000000000000
```
