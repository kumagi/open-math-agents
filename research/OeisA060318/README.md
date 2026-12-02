# Ternary digits of shifted powers of two through $10^{19}$

For every integer $0\le n\le10^{19}$, the ternary expansion of
$2^n-1$ contains a digit two except at $n=0,1,2,5,8$.
In particular, for odd $n\ge3$ in this range the only exception is
5. This is a finite verification of the digit question associated
with [OEIS A060318](https://oeis.org/A060318) and
[OEIS A370662](https://oeis.org/A370662).

The 80-digit traversal finds 122,196 exponents with no two among
their lowest 80 digits. Python recomputes their residues independently
by modular exponentiation and checks the low 160 digits. The latest
first digit two occurs at position 104, indexed from zero at the least
significant digit, for three exponents, including $n=7{,}821{,}308{,}023{,}157{,}893{,}847$.
The five exceptions are checked using their full expansions.

## Exact residue traversal

The approach adapts the trailing-digit recursion for powers of two
from [Robert I. Saye](https://cs.uwaterloo.ca/journals/JIS/VOL25/Saye/saye3.pdf)
to the shifted number $2^n-1$. At depth $k$, an exponent class with
a valid $k$-digit prefix is recorded modulo $P_k=2\cdot3^{k-1}$.
Because $2^{P_k}\equiv1\pmod{3^k}$, all class members have the
same low $k$ digits of $2^n-1$. The three representatives
$r,r+P_k,r+2P_k$ account for every possible class at the next level.
For a modulus larger than the exponent limit, each class contains
at most one candidate in the search interval.

The traversal maintains $2^r$ modulo $3^{40}$. Precomputed powers
$2^{P_k}$ and their squares give the two new residues by one exact
128-bit product each. Whenever the next ternary digit of $2^r-1$
equals two, the entire corresponding class is excluded. At a leaf,
the remaining digits through position 39 are checked directly.
Only these 40-digit survivors enter the independent Python pass.

The 72-digit traversal stores two limbs in radix $3^{36}$. It uses the
next-digit increment to discard a child before multiplying its two-limb
residue. For each retained child, exact 128-bit products and a carry
compute its residue modulo $3^{72}$. Both limbs are independently
checked in the Python pass.

The wider traversal stores its two limbs in radix $3^{40}$. Each reduction
uses the upper half of the product by $\lfloor2^{128}/3^{40}\rfloor$.
This estimates the quotient from below with error less than one before
taking the floor. One remainder comparison and correction then give
the exact quotient and remainder. The two cross products and carry
are less than $2^{128}$. The depth-eight frontier contains 256
permitted classes and is divided into 64 consecutive groups. The
collector checks each group and recombines their traversal order.

[TernaryPeriods.lean](TernaryPeriods.lean) proves the period identity,
preservation of the already checked digits, and that exactly two of
the three lifts avoid two at the next digit. The increment is
a nonzero step modulo three because
$2^{2\cdot3^k}=1+3^{k+1}t$ with $t\equiv1\pmod3$.
The executable search supplies the finite enumeration.

[TernaryCount.lean](TernaryCount.lean) proves that exactly $2^{k+1}$
classes survive the lowest $k+1$ digits in a full period of length
$2\cdot3^k$. It also proves that the count in any interval of length $N$
is at most
$$
2^{k+1}\left(\left\lfloor\frac{N}{2\cdot3^k}\right\rfloor+1\right).
$$
Choosing the first period larger than $N$ gives a bound of order
$N^{\log_3 2}$ for the number of exponents with no digit two.

[TernaryDensity.lean](TernaryDensity.lean) identifies omission from the
full digit list with avoiding two at every digit position. Using the
interval counting bound it proves that the proportion of these exponents
in intervals of length $N$ tends to zero uniformly in the starting point.
In particular, the set has upper Banach density zero and natural density zero.

## Kernel-checked verification through 10,000,000

[TernaryBounded.lean](TernaryBounded.lean) proves the correctness of the
bounded modular traversal. At each node, the usual period splits the
set of represented exponents into three residue classes. The next
digit test eliminates an entire child class. If the final period is
greater than the bound, each leaf contains at most its representative.
The leaf test then uses all of the remaining certified low digits.
The incremental implementation carries powers of two modulo $3^{65}$
through the traversal, with an invariant linking the carried residues
to the actual powers.

[TernaryFinite10m.lean](TernaryFinite10m.lean) checks the complete
traversal through $10^7$ and proves that the five listed exceptions are
exact throughout that range. It uses kernel reduction and the standard
Lean axioms. [Axiom report](axioms-ternary-10m.log)

[TernaryShards.lean](TernaryShards.lean) proves that splitting the initial
traversal frontier gives the same check as the single traversal. The
replay generator builds 64 independent Lean modules whose conclusions
give the exact bounded theorem through $10^9$. The earlier $10^8$ run
uses 16 modules.
[Kernel axiom report through $10^9$](check-ternary-1b-sharded.log)
· [Report through $10^8$](check-ternary-100m-sharded.log)

## Verification through $10^{19}$

The 256-shard search handles an extra representative in the final residue class when it fits below the exponent bound.
It checks the remaining room before unsigned additions. All 122,196 low-digit survivors were audited again by Python.
The independent Lean theorem covers every exponent through $10^{10}$ and reduces 128 kernel-checked chunks to the same five exceptions.
To replay the kernel run, use the instructions below with generator arguments
<code>10000000000 75 12 64</code>. [Kernel axiom report](check-ternary-10b-sharded.log)

    c++ -O3 -std=c++17 shifted-ternary-shards-large.cpp -o shifted-large
    mkdir -p shards-10qi
    for i in $(seq 0 255); do
      ./shifted-large 10000000000000000000 "$i" 256 > "shards-10qi/$i.tsv"
    done
    python3 collect-shards.py shards-10qi 10000000000000000000 256 > search-wide-10qi.tsv
    shasum -a 256 -c search-wide-10qi.sha256
    python3 audit-survivors.py search-wide-10qi.tsv --digits 80 | diff -u audit-10qi.tsv -

## Earlier replays

    c++ -O3 -std=c++17 shifted-ternary-shards.cpp -o shifted-ternary-shards
    mkdir -p shards-1qi
    for i in $(seq 0 63); do
      ./shifted-ternary-shards 1000000000000000000 "$i" 64 > "shards-1qi/$i.tsv"
    done
    python3 collect-shards.py shards-1qi 1000000000000000000 64 > search-wide-1qi.tsv
    shasum -a 256 -c search-wide-1qi.sha256
    awk '$1!="survivor"' search-wide-1qi.tsv | diff -u search-counts-1qi.tsv -
    python3 audit-survivors.py search-wide-1qi.tsv --digits 80 | diff -u audit-1qi.tsv -

An earlier run used the same executable and 32 shards through $10^{17}$.

    mkdir -p shards
    for i in $(seq 0 31); do
      ./shifted-ternary-shards 100000000000000000 "$i" 32 > "shards/$i.tsv"
    done
    python3 collect-shards.py shards 100000000000000000 32 > search-wide-100q.tsv
    shasum -a 256 -c search-wide-100q.sha256
    awk '$1!="survivor"' search-wide-100q.tsv | diff -u search-counts-100q.tsv -
    python3 audit-survivors.py search-wide-100q.tsv --digits 80 | diff -u audit-100q.tsv -

The earlier run through $10^{16}$ used 72 digits.

    c++ -O3 -std=c++17 shifted-ternary-wide.cpp -o shifted-ternary-wide
    ./shifted-ternary-wide 10000000000000000 > search-wide-10q.tsv
    shasum -a 256 -c search-wide-10q.sha256
    awk '$1!="survivor"' search-wide-10q.tsv | diff -u search-counts-10q.tsv -
    python3 audit-survivors.py search-wide-10q.tsv --digits 72 | diff -u audit-10q.tsv -

The earlier run through $10^{15}$ used the same executable.

    ./shifted-ternary-wide 1000000000000000 > search-wide-1q.tsv
    shasum -a 256 -c search-wide-1q.sha256
    awk '$1!="survivor"' search-wide-1q.tsv | diff -u search-counts-1q.tsv -
    python3 audit-survivors.py search-wide-1q.tsv --digits 72 | diff -u audit-1q.tsv -

The earlier 40-digit enumeration through $10^{14}$ can also be replayed.

    c++ -O3 -std=c++17 shifted-ternary.cpp -o shifted-ternary
    ./shifted-ternary 100000000000000 > search-100t.tsv
    shasum -a 256 -c search-100t.sha256
    awk '$1!="survivor"' search-100t.tsv | diff -u search-counts-100t.tsv -
    python3 audit-survivors.py search-100t.tsv | diff -u audit-100t.tsv -

For the Lean certificate, run the following from the
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
checkout at <code>9097e2f90e66d2f6244209cb1c07f7120d17ec53</code>.

    export LEAN_PATH=/absolute/path/to/this/research/directory
    lake env lean --root="$LEAN_PATH" -o "$LEAN_PATH/TernaryPeriods.olean" "$LEAN_PATH/TernaryPeriods.lean"
    lake env lean --root="$LEAN_PATH" -o "$LEAN_PATH/TernaryCount.olean" "$LEAN_PATH/TernaryCount.lean"
    lake env lean --root="$LEAN_PATH" -o "$LEAN_PATH/TernaryDensity.olean" "$LEAN_PATH/TernaryDensity.lean"
    lake env lean --root="$LEAN_PATH" -o "$LEAN_PATH/TernaryBounded.olean" "$LEAN_PATH/TernaryBounded.lean"
    lake env lean --root="$LEAN_PATH" "$LEAN_PATH/TernaryFinite10m.lean"

To replay the $10^9$ kernel check after building the common modules above, run

    source_dir="$LEAN_PATH"
    batch=$(mktemp -d)
    python3 "$source_dir/prepare-kernel-shards.py" "$batch" 1000000000 75 10 32
    export LEAN_PATH="$source_dir:$batch"
    lake env lean --root="$source_dir" -o "$source_dir/TernaryShards.olean" "$source_dir/TernaryShards.lean"
    for file in "$batch"/TernaryChunk*.lean; do
      lake env lean --root="$batch" -o "${file%.lean}.olean" "$file"
    done
    lake env lean --root="$batch" "$batch/TernaryFiniteSharded.lean"

[Period axiom report](check-ternary-periods.log) · [Counting axiom report](check-ternary-count.log) · [Density axiom report](check-ternary-density.log)
