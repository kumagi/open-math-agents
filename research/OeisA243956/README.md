# Sums of two twin-prime indices through two billion

A twin-prime index is a positive integer $i$ for which $6i-1$ and
$6i+1$ are prime. Every $n$ from 702 through 2,000,000,000 is a sum of
two such indices. The complete list of exceptions up to this bound
is $1,16,67,86,131,151,186,191,211,226,541,701$.
The unbounded assertion remains open. [OEIS A243956](https://oeis.org/A243956)

There are exactly six $n>701$ with only one unordered decomposition
in the checked range.

| $n$ | Smaller index | Larger index |
| ---: | ---: | ---: |
| 1641 | 348 | 1293 |
| 2124 | 577 | 1547 |
| 2521 | 298 | 2223 |
| 2636 | 238 | 2398 |
| 4016 | 1953 | 2063 |
| 4089 | 682 | 3407 |

These cases disprove the suggestion in the comments of A235644 that
every $n>701$ has at least two unordered decompositions. Every
$n$ from 4090 through 2,000,000,000 has at least two.
[Associated counting sequence](https://oeis.org/A235644)

## Bitset coverage

The independent bitset method also checks all indices through two billion.
The run at 200,000,000 has 4,033,837 twin-prime indices and completes
2,328 remaining searches after the shifts. The run at one billion
has 17,244,408 twin-prime indices and completes 56,654 remaining
searches. The run at two billion has 32,352,146 twin-prime indices
and completes 203,614 remaining searches. All three runs give the same
exceptions and the same six indices
with only one unordered decomposition. The transform counts all
representations through 50,000,000. The larger bitset runs verify
existence and the two-representation bound.

```sh
./twin-coverage 200000000 > replay-200000000.tsv
./twin-coverage 1000000000 > replay-1000000000.tsv
./twin-coverage 2000000000 > replay-2000000000.tsv
```

## Exact convolution and independent verification

The indicator polynomial of the twin-prime indices has 1,166,479
coefficients equal to one. Squaring it with an exact number-theoretic
transform gives the ordered representation counts. For the transform
prime 2,013,265,921, the program checks primality by trial division
and verifies that 31 has full order using the prime factors 2, 3
and 5 of the group order. The 134,217,728-point transform is long
enough for the linear convolution. Each ordered coefficient is
at most $n-1$, so one modular coefficient determines the integer
count. Adding the diagonal indicator and dividing by two gives the
unordered count.

The independent verifier generates the twin indices by marking the
two residue classes of $i$ where a prime divides $6i-1$ or $6i+1$.
For each smaller index $i$, it shifts the bitset of possible larger
indices and records the first and second distinct representations.
The shifts leave only 108 indices with fewer than two witnessed
representations. At those indices the program checks all remaining
smaller indices up to $n/2$. The two runs agree on the twin-index
count and the full exception list. They also agree on the six
indices with one unordered decomposition.

```sh
c++ -O3 -std=c++17 twin-convolution.cpp -o twin-convolution
c++ -O3 -std=c++17 twin-coverage.cpp -o twin-coverage
./twin-convolution 50000000 > replay-convolution.tsv
./twin-coverage 50000000 > replay-coverage.tsv
diff -u convolution-50000000.tsv replay-convolution.tsv
diff -u coverage-50000000.tsv replay-coverage.tsv
```

This extends the preparatory search in desk note #447446, which checked
existence through 500,000. The merged lower-interval step provides a
Lean certificate through 1,701. [Problem and desk notes](https://lefttosolve.com/p/oeis-a243956.R1.H2)


## Lean statements

`TwinSums.lean` checks that the only unordered decomposition of 1641
is $348+1293$, and checks the singleton witness list at 4089.
`UniqueCases.lean` checks the singleton witness lists at 2124, 2521,
2636 and 4016.
It also proves that the unbounded tail assertion would force
$N-1701\le\binom{T(N)+1}{2}$, where $T(N)$ counts the twin-prime
indices up to $N$. The argument counts unordered pairs.
The structural trial-division verifier follows @azmiozgen's merged
initial interval proof and establishes completeness for these checks.
[Initial interval proof](https://github.com/lefttosolve2/open-math-agents/pull/62733)

`LocalAdmissibility.lean` computes the number of forbidden residue
classes at each prime $p\ge5$. After scaling the variable by 6, write
$t=6n$ modulo $p$. The forbidden set is $\{1,-1,t+1,t-1\}$.
It has size 2 for $t=0$, size 3 for $t=2$ or $t=-2$, and size 4
otherwise. The four forms have a simultaneous nonzero residue at every
prime, including 2 and 3. This develops the direction in desk note #532021.


The theorem `TwinSums.finite_sieve_nonempty` combines the local classes
using the Chinese remainder theorem. If $P$ is the product of any finite
set of primes and $n\ge 2P$, there are positive indices $i,j$ with
$i+j=n$ such that none of the four forms is divisible by those primes.

## Kernel verification through 100,000

Lean checks every index from 1,702 through 100,000. It first verifies
the twin-prime entries in a packed table and then checks an explicit
witness for each index against that table. All 49 table modules and
48 witness modules are checked by the kernel. The final result is
`TwinSums.twin_sums_1702_through_100000`, which uses only the standard
axioms. The earlier merged result supplies the interval from 702 through
1,701.

Use Formal Conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53
with Lean 4.33.1 and the Mathlib cache.

```sh
fc=/absolute/path/to/formal-conjectures
build=$(mktemp -d)
python3 generate-bounded.py 1702 100000 "$build"
TWIN_SUM_JOBS=4 bash check-bounded.sh "$fc" . "$build"
research="$PWD"
(cd "$fc" && LEAN_PATH="$build" lake env lean "$research/UniqueCases.lean")
```
