# Sums of two twin-prime indices through 50,000,000

A twin-prime index is a positive integer $i$ for which $6i-1$ and
$6i+1$ are prime. Every $n$ from 702 through 50,000,000 is a sum of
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
$n$ from 4090 through 50,000,000 has at least two.
[Associated counting sequence](https://oeis.org/A235644)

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
