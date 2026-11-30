# A166944 difference records through index 2 × 10¹⁸

For [Shevelev’s sequence A166944](https://oeis.org/A166944), exact replay covers
all indices from 2 through 2,000,000,000,000,000,000. There are 4,622
differences greater than one, of which 59 are strict records. All 57
records of value R > 5 first occur at n = R + 2 with a(n − 1) = 2R.
Each has R and R − 2 prime. The largest record is
1,577,311,321,124,677,111 at index 1,577,311,321,124,677,113.
The final sequence value is 5,154,622,642,269,744,902.
The [twin-prime conjecture for all records](https://arxiv.org/abs/0910.4676)
and the alignment assertion for all records remain open.

## Skipping unit differences

After computing a(s), put b = a(s) − s − 1. If every intervening difference
is one, the next prospective gcd at n is gcd(n, b) for even n and
gcd(n − 2, b + 2) for odd n. Both offsets are positive and odd.
An even nonunit difference first becomes possible at a multiple of 2p for
some prime p dividing b. An odd nonunit difference first becomes possible
at an index congruent to p + 2 modulo 2p for some prime p dividing b + 2.
The earliest of these indices gives the next event. The verifier computes
the actual gcd at that index.

`AffineRuns.lean` proves that every difference from index three is odd and
that all differences are one up to the earliest prime hit. Its theorem
`record_odd` applies to every strict record above five. The recurrence
was also computed one index at a time through 100,000,000 and produced
the same records, event count and final value as the accelerated method.
The results agree with the previously
[kernel-checked record boundary at index 11,751,795,063](https://github.com/tara-sooo/A166944-Lean/blob/a05fb69fa826efed102c141a5be901bbcfaa9f9f/A166944/VerifiedBoundaryRecordExtension.lean).
The accelerated path can also be checked in Lean through the full
2 × 10¹⁸ bound. The external verifier independently reproduces the
record list and event count.

## Reproduce and verify

From this directory, run the following commands with a C++17 compiler that
supports unsigned 128-bit arithmetic and with Python 3.

```sh
c++ -O3 -std=c++17 record-scan.cpp -o record-scan
./record-scan 100000000 --direct > direct.tsv
diff -u direct-100m.tsv direct.tsv
./record-scan 100000000 > accelerated.tsv
diff -u direct.tsv accelerated.tsv
./record-scan 2000000000000000000 > replay.tsv
diff -u scan-2e18.tsv replay.tsv
python3 audit.py scan-2e18.tsv audit-2e18.json
```

The C++ scan factors offsets with trial division and Pollard rho. It
uses the [deterministic twelve-base bound of Sorenson and Webster](https://doi.org/10.1090/mcom/3134)
for primality. The Python verifier independently checks every offset
factorization and replays the same orbit with a quotient-based formula
for the first hits. Its supplied Lucas certificates prove primality
recursively by fully factoring each candidate's predecessor.
The verification checks all 7,899 offset factorizations and 17,277
prime certificates, including both primes of each record pair, using
Python integer arithmetic.

Every `record` row lists the index, difference, preceding sequence
value, new value, alignment flag, and twin-prime flag. The `complete`
row lists the final index, final value, number of nonunit differences,
number of records, largest record, and counts of alignment and
twin-prime failures among records above five.

The formal lemmas were checked with Lean 4.33.1 against the project's
pinned Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Build the problem module
and run the following from that checkout.

```sh
lake build 'FormalConjectures.OEIS.«166944»'
lake env lean /absolute/path/to/AffineRuns.lean
```

## Check the full prefix in Lean

The generated proof uses the pinned checkout and the same
`audit-2e18.json` ledger. From this directory, with an absolute path
to that checkout, run:

```sh
kernel_build=$(mktemp -d)
python3 generate-lean.py audit-2e18.json "$kernel_build"
bash check-kernel.sh /absolute/path/to/formal-conjectures . "$kernel_build"
```

`Pratt.lean` proves soundness of the recursive Lucas primality checks,
including completeness of the input prime factorizations.
`Replay.lean` proves that each verified interval preserves the current
value, the largest difference with an attained witness, and the
alignment and twin-prime conclusions for every earlier strict record
above five. The generated blocks use kernel reduction with
`by decide` for the bounded arithmetic. The final module checks these
theorems:

- `record_before_bound` proves the two record conclusions at every
  index up to 2,000,000,000,000,000,000.
- `claims_for_record_value` proves the two conclusions for every
  strict record value from 6 through 1,577,311,321,124,677,111.
- `endpoint_value` proves the exact value of the recurrence at the
  final index.

The final module prints the axioms of each theorem. The replay and
primality witnesses use only `propext`, `Classical.choice`, and
`Quot.sound`.
