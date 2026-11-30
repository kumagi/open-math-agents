# Partial exclusions for the converse in A224274

Let $a(n)=inom{4n-1}{n-1}$ for $n\ge1$. The converse asks whether
$a(n)\equiv1\pmod{n^3}$ for an index $n\ge2$ forces $n$ to be an odd
prime. The [OEIS entry](https://oeis.org/A224274) states the conjecture.

## Lean results

For every prime $p$, every $e\ge0$, and every $m>0$,
`a_prime_power_mul_modEq` proves $a(p^e m)\equiv a(m)\pmod p$.
When the upper and lower arguments of the binomial coefficient are
of the form $p x-1$ and $p y-1$, their last base-$p$ digits are
both $p-1$. Applying Lucas's theorem repeatedly gives the result.
In particular, for $e>0$ and $mge2$, a solution at $p^e m$ forces
$p\mid a(m)-1$. A prime $p>a(m)-1$ excludes the index.

`a_two_pow_cast` and `not_congruent_two_pow` prove that all positive
powers of two are excluded. For $n=2^t$ and $1\le j<n$, cancel the
same power of two from the numerator $4n-j$ and the denominator $j$.
The reduced denominator is odd and the reduced numerator is its
negative modulo 8. Thus $a(2^t)\equiv-1\pmod8$.
The kernel checks these theorems against the merged sequence definition.
The related carry exclusion is due to @EuclidesPinheiro in the
[merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/58501).

## Finite search

The exact search excludes all 1,851,066 composite indices up to 2,000,000.
For each tested prime factor $p$, it uses Lucas's theorem for the cofactor
test modulo $p$. For the 314 indices that pass every such test, the
search evaluates the binomial coefficient modulo a prime power $p^{3e}$
with $p^emid n$. It strips the factors of $p$ from numerator and
denominator before inverting the latter. Each row in `witnesses.tsv`
records the index, prime, modulus, and a residue different from one.
Twelve of the 314 indices have more than one distinct prime factor.
They are $6,155,297,768,3267,3775,21299,22221,24576,555741,576913,782217$.
A separate program constructs the entire binomial coefficient with GMP
and verifies all 314 residues. This search and its residue certificates
use exact integer arithmetic. The unbounded converse remains open.

## Scaling congruences

For $n=pm$, the extra factors in the product for $a(n)/a(m)$ have
the form $1+3n/j$ with $p\nmid j$. When $j$ and $n-j$ are both in
the product, their two factors multiply to $1+12n^2/(j(n-j))$
in the ring of residues modulo a power of $p$. The Lean theorem
`a_prime_scale_modEq_paired` checks this identity and the cancellation
over all pairs when the midpoint is absent. For odd $p$ it gives
$a(p^{e+1}m)\equiv a(pm)\pmod{p^4}$. For $p=2$ it gives
$a(2^{e+1}m)\equiv a(2m)\pmod{64}$. In particular, an obstruction at
$a(p)$ modulo $p^4$ excludes all composite powers of an odd prime $p$.
A separate scaling argument rules out twice a positive power of any prime.

## Extension through 100,000,000

The combined search excludes all 94,238,544 composite indices through
100,000,000. In the additional interval from 2,000,001 through 100,000,000,
1,104 indices pass every Lucas test. For the 1,102 prime powers, GMP
computes the term at the prime base exactly. The scaling theorems
above exclude the corresponding indices. The two other indices
6,594,129 and 47,832,147 are excluded by direct GMP computation of
the full binomial coefficients. The residues are respectively 328,120
modulo 531,441 and 9,553 modulo 19,683.

`large-candidates.tsv` and `large-witnesses.tsv` contain the records.
The totals in `large-scan.tsv` record the interval, number of composites,
number of Lucas candidates, prime-power exclusions, full-coefficient
exclusions and unresolved count. The composite totals agree with the
differences of the independent quotient-summation prime counts in
`large-prime-counts.tsv`. [Prime-count checker](https://github.com/kumagi/open-math-agents/blob/ccad47f770e3f3e27f57e148632133c42c096475/research/OeisA113257/prime-count-check.py)

## Extension through 1,000,000,000

The segmented search excludes all 949,152,465 composite indices through
1,000,000,000. The interval above 100,000,000 contributes 854,913,921
composites, of which 2,286 pass the Lucas tests. The base-prime
congruences exclude 2,284 of them. Direct GMP binomial computations
exclude the last two.

| Index | Modulus | Residue |
| ---: | ---: | ---: |
| 283,686,649 | 22,830,566,711,363,945,166,017,449 | 16,560,305,691,576,408,828,653,227 |
| 526,153,617 | 19,683 | 11,644 |

The first index is $16{,}843^2$. The term at 16,843 itself is
congruent to one modulo $16{,}843^4$, so the scan computes the full
binomial coefficient at the square. The Lean theorem
`prime_pow_candidate_forces_square` proves that any counterexample
at a composite prime power forces one at the corresponding prime
square. In combination with the finite search, this excludes
every composite power of every prime up to 31,622.

The segmented implementation removes prime factors in ascending
order and uses a fixed-size interval buffer. It reproduces the exact
candidate set of the original implementation through 2,000,000.
The files `billion-candidates.tsv`, `billion-witnesses.tsv`,
`billion-scan.tsv` and `billion-prime-counts.tsv` record the extension.

## Cubic scaling and bounded cofactors

For every odd prime $p$, $m>0$, and $r>0$ with $p^r\mid pm$, the
Lean theorem `a_odd_prime_scale_modEq_power` gives
$a(pm)\equiv a(m)\pmod{p^{3r}}$. This is the form of the classical
Jacobsthal congruence needed here. The proof pairs denominator units
and sums the inverse-square correction modulo $p^r$. Multiplication
by 2 permutes the units and multiplies the sum of their squares by 4,
so three times that sum vanishes. The factor 12 in the correction
supplies the factor of three when $p=3$.
[Granville, Binomial coefficients modulo prime powers](https://www.cecm.sfu.ca/organics/papers/granville/paper/binomial/html/node2.html)

Iterating the $r=1$ case gives the necessary condition
$p^3\mid a(m)-1$ for a counterexample at $p^em$ with $e\ge1$ and
$m\ge2$.

The Lean theorem `not_congruent_small_prime_free_cofactor` excludes
every $p^em$ with $e\ge1$, $2\le m\le12$, $p$ prime and $p\nmid m$.
For odd $p$ the cubic condition reduces the check to a finite range,
using $a(m)-1<3000^3$. For $p=2$ it suffices to check the term at $2m$
modulo $64$ for all $e\ge2$ and directly modulo $(2m)^3$ for $e=1$.
The finite checks are evaluated by the Lean kernel.

## Extension through 4,294,967,295

The segmented scan excludes all 4,091,687,073 composite indices up to
$2^{32}-1$. Of the 3,142,534,608 composites above one billion, 3,258
pass every Lucas check. Each is a prime power and is excluded by
an exact GMP computation at its prime base and the Lean scaling
theorems. Together with `prime_pow_candidate_forces_square`, the
search excludes all composite powers of all primes up to 65,535,
without placing a bound on the exponent.

The segmented implementation reproduces the dense candidate lists on
both 2 through 2,000,000 and 2,000,001 through 25,000,000. The
interval counts agree with the independent prime counts in
`uint32-prime-counts.tsv`. The remaining records are in
`uint32-scan.tsv`, `uint32-candidates.tsv` and `uint32-witnesses.tsv`.

## Prime-power bases through 100,000,000,000

For any odd prime $p$, `odd_prime_square_candidate_iff_seed` proves
that $a(p^2)\equiv1\pmod{p^6}$ if and only if $a(p)\equiv1\pmod{p^6}$.
At any prime $p\ge5$, `a_prime_seed_iff_wolstenholme` proves that
$a(p)\equiv1\pmod{p^4}$ if and only if
$\binom{2p-1}{p-1}\equiv1\pmod{p^4}$. In the proof, the pair
corrections for the two binomial coefficients have the same unit
denominators and differ by a factor of six. Thus every counterexample
at a composite prime power of a prime $p\ge5$ must have a
Wolstenholme prime as its base.

By Theorem 1.1 of Booker, Hathi, Mossinghoff and Trudgian, the only
Wolstenholme primes below $10^{11}$ are $16{,}843$ and $2{,}124{,}679$.
Both corresponding values of $a(p)$ fail the test modulo $p^6$.
The file `wolstenholme-seeds.tsv` records $p$, $a(p)\bmod p^4$, $p^6$,
and $a(p)\bmod p^6$. The two GMP calculations, one using the full
binomial and the other using products of the reduced factors, agree
on every residue. Including the direct Lean exclusions for $p=2,3$,
this excludes every composite power of every prime $p<10^{11}$,
with no limit on the exponent.
[Booker et al., Wolstenholme and Vandiver primes](https://arxiv.org/abs/2101.11157)

The Lean theorem `no_prime_pow_of_wolstenholme_list` verifies the
deduction from the published list and the two residue checks. The
published enumeration and the GMP computations are its hypotheses.

## Reduction to super-Wolstenholme primes

For primes $p\ge7$, the comparison between $a(p)$ and
$\binom{2p-1}{p-1}$ extends from modulus $p^4$ to $p^5$.
In the squared paired products, the quadratic term is a multiple of
$p^4$ times a combination of the first two power sums of the inverse
paired denominators. Modulo $p$, these sums reduce, up to sign, to
the inverse-square and inverse-fourth-power sums over all nonzero
residues. Both vanish when $p\ge7$, so the quadratic term vanishes
modulo $p^5$. The same factor-of-six comparison then gives
$a(p)\equiv1\pmod{p^5}$ if and only if
$\binom{2p-1}{p-1}\equiv1\pmod{p^5}$.

The Lean theorem `prime_pow_candidate_forces_super_wolstenholme`
proves that a counterexample at a composite prime power would have
a prime base $p\ge7$ satisfying this stronger congruence. The theorem
`no_prime_pow_of_no_super_wolstenholme` therefore derives the entire
prime-power case from McIntosh's conjecture that no
super-Wolstenholme primes exist.
[Booker et al., Wolstenholme and Vandiver primes, Section 1](https://arxiv.org/abs/2101.11157)

## Reproduction

Use the pinned Formal Conjectures checkout with the Open Math Agents
statement module. From that checkout, after the statement has been made
available in `OMAStatements`, run the following Lean commands.

```sh
lake build OMAStatements.S_oeis_a224274
lake env lean /absolute/path/to/research/OeisA224274/BasicCongruences.lean
```

The scanner covers four adjacent inclusive intervals. The exact
binomial verifier reads the combined rejection rows on standard input.

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror scan.cpp -o scan
./scan 2 500000
./scan 500001 1000000
./scan 1000001 1500000
./scan 1500001 2000000
c++ -O3 -std=c++17 verify-candidates.cpp -lgmpxx -lgmp -o verify-candidates
./verify-candidates < witnesses.tsv
```

The extended scan uses the same executable. Filter the candidate rows and
send them to the GMP program for the final checks.

```sh
./scan 2000001 25000000 --lucas-only
./scan 25000001 50000000 --lucas-only
./scan 50000001 75000000 --lucas-only
./scan 75000001 100000000 --lucas-only
c++ -O3 -std=c++17 check-lucas-candidates.cpp -lgmpxx -lgmp -o check-lucas-candidates
./check-lucas-candidates < large-candidates.tsv
```

For the segmented extension, run the same scanner on these inclusive
intervals. The checker verifies the candidate rows using the two
prime-power congruences and the full binomial computations.

```sh
for hi in 200000000 300000000 400000000 500000000 600000000 700000000 800000000 900000000 1000000000; do
  ./scan "$((hi - 99999999))" "$hi" --segmented-lucas
done
./check-lucas-candidates < billion-candidates.tsv
```

For the last extension, run the eight inclusive intervals and verify the
collected candidate rows.

```sh
before=1000000000
for hi in 1400000000 1800000000 2200000000 2600000000 3000000000 3400000000 3800000000 4294967295; do
  ./scan "$((before + 1))" "$hi" --segmented-lucas
  before=$hi
done
./check-lucas-candidates < uint32-candidates.tsv
```

The two Wolstenholme-prime checks and the small check at 3 can be
reproduced together.

```sh
c++ -O3 -std=c++17 check-wolstenholme-seeds.cpp -lgmpxx -lgmp -o check-wolstenholme-seeds
./check-wolstenholme-seeds
```
