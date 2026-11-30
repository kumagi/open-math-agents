# A prime plus powers of two through 1,200,000,000

The exact [Gallagher lower-density theorem](Density.md) is also checked
in Lean, with a quantitative estimate in terms of the number of powers.

For each integer $n$ from 2 to 1,200,000,000, two exact algorithms
agree on the minimum number of powers of two needed in a
representation of $n$ as a prime plus such a sum. The only integer in
this interval that needs four powers is Grechuk's published example,
$1{,}117{,}175{,}146$. The only odd integer that needs three powers is
its predecessor, $1{,}117{,}175{,}145$. The two share the prime
$1{,}117{,}175{,}107$. Their offsets are $2^1+2^2+2^5$ and
$2^0+2^1+2^2+2^5$, respectively. The earlier certificate for the
even example appears in [linrock’s Lean proof](https://github.com/linrock/math-proofs/blob/bed1ae569eaac7109327f644fa149b902b562873/erdos-10/Solution.lean#L36).

| Minimum | Even | Odd | Total | First |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 60,454,704 | 60,454,705 | 2 |
| 1 | 60,454,729 | 493,460,247 | 553,914,976 | 4 |
| 2 | 493,460,246 | 46,085,047 | 539,545,293 | 16 |
| 3 | 46,085,023 | 1 | 46,085,024 | 906 |
| 4 | 1 | 0 | 1 | 1,117,175,146 |

The increasing-index recurrence sets the minimum to zero at primes.
At a composite $n$, it is one plus the smallest minimum among
$n-2^j$ for admissible $j$. Removing an added power from any nonempty
representation yields one such predecessor. Adding the power back
gives the other inequality. The second method computes successive
sets of represented integers using a bitset. Each successive set is
the union of the previous set with all translates by one power of
two. Both have their own Eratosthenes sieve. Their byte-per-integer
outputs agree across the full interval. The two values 0 and 1
are encoded by the sentinel byte 255.

[BinaryWeight.lean](BinaryWeight.lean) proves that membership in
the Formal Conjectures representation set is equivalent to having
a prime $p\le n$ for which the binary weight of $n-p$ is at most
the requested budget. It checks the two displayed representations
and the shared prime using a Lucas certificate.
For even $n\ge2$, the checked parity identity reduces membership to
using the prime two or shifting a representation of $n-1$.
The exact scan verifies a finite interval related to [Erdős Problem
10](https://www.erdosproblems.com/10).

## Replay

    c++ -O3 -std=c++17 scan-representations.cpp -o scan-representations
    ./scan-representations 1200000000 recurrence recurrence.bin
    ./scan-representations 1200000000 dilation dilation.bin
    cmp recurrence.bin dilation.bin
    shasum -a 256 -c representation-sha256.txt
    python3 summarize-representations.py recurrence.bin 1000000 10000000 100000000 1000000000 1117175146 1200000000 > counts.tsv
    diff -u representation-counts.tsv counts.tsv

To check the Lean file, use [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
at commit <code>9097e2f90e66d2f6244209cb1c07f7120d17ec53</code>.
The compact Lucas helper is reused from the Cunningham-chain certificate.

    lake build 'FormalConjectures.ErdosProblems.«10»'
    export LEAN_PATH=/absolute/path/to/this/directory
    lake env lean --root="$LEAN_PATH" -o "$LEAN_PATH/Pratt.olean" "$LEAN_PATH/Pratt.lean"
    lake env lean --root="$LEAN_PATH" "$LEAN_PATH/BinaryWeight.lean"
