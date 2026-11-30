# Ternary digits of shifted powers of two through ten trillion

For every integer $0\le n\le10^{13}$, the ternary expansion of
$2^n-1$ contains a digit two except at $n=0,1,2,5,8$.
In particular, for odd $n\ge3$ in this range the only exception is
5. This is a finite verification of the digit question associated
with [OEIS A060318](https://oeis.org/A060318) and
[OEIS A370662](https://oeis.org/A370662).

The search identifies exactly 1,356,241 exponents in this interval
whose lowest 40 digits avoid two. Python independently recomputes
all of their residues by modular exponentiation and checks the low
160 digits. The largest index of a first digit two is 72, measured
from zero at the least significant digit. It is attained at
$n=934{,}517{,}084{,}028$. The five surviving exponents are small
enough to check by computing the entire numbers.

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

[TernaryPeriods.lean](TernaryPeriods.lean) proves the period identity,
preservation of the already checked digits, and that exactly two of
the three lifts avoid two at the next digit. The increment is
a nonzero step modulo three because
$2^{2\cdot3^k}=1+3^{k+1}t$ with $t\equiv1\pmod3$.
The executable search supplies the finite enumeration.

## Replay

    c++ -O3 -std=c++17 shifted-ternary.cpp -o shifted-ternary
    ./shifted-ternary 10000000000000 > search-10t.tsv
    shasum -a 256 -c search-10t.sha256
    awk '$1!="survivor"' search-10t.tsv | diff -u search-counts-10t.tsv -
    python3 audit-survivors.py search-10t.tsv | diff -u audit-10t.tsv -

For the Lean certificate, run the following from the
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
checkout at <code>9097e2f90e66d2f6244209cb1c07f7120d17ec53</code>.

    lake env lean /absolute/path/to/TernaryPeriods.lean

[Axiom report](check-ternary-periods.log)
