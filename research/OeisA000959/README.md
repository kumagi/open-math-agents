# Dyadic residue windows in the modified lucky numbers

Let $b$ be the zero-indexed lucky number sequence with its first
entry replaced by 2 and its third entry replaced by 5. For every dyadic
stride $2\le r\le 2^{24}$ and every $1\le i\le 2r$, there is a
$j\in[0,r]$ for which
$$
b(i+j+r)\not\equiv b(i+j)\pmod 4.
$$
This verifies 67,108,860 eligible starts for hypothesis H2 in the
[merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/18203)
of the modified Gilbreath question from [OEIS A000959](https://oeis.org/A000959).

For each stride, mark the indices $a=1,\ldots,3r$ at which $b(a+r)$
and $b(a)$ agree modulo four. A start can fail precisely when its
$r+1$ consecutive marks are all equalities. The program checks the
maximum run of equalities over the whole interval. The longest run
across these 24 strides has length 27, at stride $2^{23}$.

The sieve starts with the odd integers in a finite prefix. At the
next stage it selects the required live rank, obtains the stride $L$,
and deletes one-based ranks $L,2L,3L,\ldots$ from right to left.
The rank in the previous stage that corresponds to index $i$ is
$i+\lfloor i/(L-1)\rfloor$ on zero-based indices. Therefore every
retained prefix agrees with the infinite sieve wherever the finite
prefix still has a value. The program requires enough retained
values to cover all requested indices.

The larger run uses live bits in 64-bit words and a Fenwick tree
over word populations. Dense deletions are evaluated in a single
pass using ranks in the row before deletion. The two tree
implementations give identical reports through stride $2^{21}$.
The run through $2^{24}$ independently checks 257 individual lucky
entries by the inverse-rank formula, using the previously generated
strides. The last of the 67,108,865 required lucky entries is
1,464,816,565. [Complete report](check-24.tsv)

## Kernel-checked finite statement

[LuckyBounded.lean](LuckyBounded.lean) proves that the inverse rank
evaluation agrees with the repository's sieve and that its residue
test implies H2 at the tested stride. It checks H2 through stride
128 by kernel reduction on the project's pinned Lean version.
This theorem uses only the standard Lean axioms.
[Axiom report](check-lucky-bounded.log)

## Reproduce

    c++ -O3 -std=c++17 -DLUCKY_USE_WORDS sieve.cpp -o sieve-words
    ./sieve-words 1073741824 24 | diff -u check-24.tsv -
    c++ -O3 -std=c++17 sieve.cpp -o sieve-positions
    ./sieve-positions 134217728 21 | diff -u check-21.tsv -
    ./sieve-words 134217728 21 | diff -u check-21.tsv -

To replay Lean, make the repository's statement and reduction modules
available on LEAN_PATH, then check the file with Lean 4.33.1 inside
the [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
checkout at revision <code>9097e2f90e66d2f6244209cb1c07f7120d17ec53</code>.
