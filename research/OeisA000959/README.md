# Dyadic residue windows in the modified lucky numbers

Let $b$ be the zero-indexed lucky number sequence with its first
entry replaced by 2 and its third entry replaced by 5. For every dyadic
stride $2\le r\le 2^{25}$ and every $1\le i\le 2r$, there is a
$j\in[0,r]$ for which
$$
b(i+j+r)\not\equiv b(i+j)\pmod 4.
$$
This verifies 134,217,724 eligible starts for hypothesis H2 in the
[merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/18203)
of the modified Gilbreath question from [OEIS A000959](https://oeis.org/A000959).

For each stride, mark the indices $a=1,\ldots,3r$ at which $b(a+r)$
and $b(a)$ agree modulo four. A start can fail precisely when its
$r+1$ consecutive marks are all equalities. The program checks the
maximum run of equalities over the whole interval. The longest run
across these 25 strides has length 27, at stride $2^{23}$.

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
Each larger run independently checks 257 individual lucky entries
by the inverse-rank formula, using the previously generated strides.
The last of the 134,217,729 required lucky entries through $2^{25}$
is 3,035,420,893. For this last stride the longest equality run is 26.
[Report through $2^{25}$](check-25.tsv) · [Report through $2^{24}$](check-24.tsv)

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

## The two modified Gilbreath heads through 67,108,864

Using the same 67,108,865-term input prefix, the exact difference
calculation checks head one at depths 1 through 268. At depth 268
all 67,108,596 positive columns are in $\{0,2\}$. Absolute
differences preserve this set, and $|0-1|=|2-1|=1$, so all remaining
heads in the finite triangle are one. The two first terms 2 and 4
give identical first difference rows. This verifies both proposed
first terms through depth 67,108,864. In the same triangle, the
amplitude hypothesis H1 holds for all dyadic depths through $2^{24}$.

The smaller run independently reproduces convergence at depth 139
for the 200,000-term prefix reported on the [problem board](https://lefttosolve.com/p/oeis-a000959).
[Larger run](gilbreath-67m.tsv) · [Control run](gilbreath-200k.tsv)

[LuckyCone.lean](LuckyCone.lean) proves the finite implication for
both modified sequences using the merged reduction's tail parity
and cone lemmas. [Axiom report](check-LuckyCone.log)

    c++ -O3 -std=c++17 gilbreath-window.cpp -o gilbreath-window
    ./gilbreath-window 4000000 200000 512 | diff -u gilbreath-200k.tsv -
    ./gilbreath-window 1073741824 67108865 2048 | diff -u gilbreath-67m.tsv -

## Extension through 134,217,728

The larger prefix reproduces the earlier mismatch data and verifies the
new stride $2^{25}$. In the difference triangle the head is one at
each depth through 367, where every positive column is in $\{0,2\}$.
The same finite-cone implication now gives both head variants through
depth 134,217,728 and H1 at every dyadic depth through $2^{25}$.
[Complete head and amplitude report](gilbreath-134m-heads.tsv)

    c++ -O3 -std=c++17 -DLUCKY_REPORT_DYADIC gilbreath-window.cpp -o gilbreath-combined
    ./gilbreath-combined 1800000000 134217729 2048 > replay-134m.tsv
    awk '$1=="lucky-prefix" || $1=="stride"' replay-134m.tsv | diff -u check-25.tsv -
    awk '$1!="lucky-prefix" && $1!="stride"' replay-134m.tsv | diff -u gilbreath-134m-heads.tsv -

## Residue translations at a finite sieve stage

Let $L_1,\ldots,L_k$ be the first $k$ odd strides, and write
$D=\prod_j(L_j-1)$ and $E=\prod_j L_j$. The stage $s_k$ satisfies
$s_k(i+tD)=s_k(i)+2tE$ for every $i,t\ge0$. Since $E$ is odd,
translation by $D$ swaps its two residue classes modulo four.
The product $D$ is divisible by $2^k$. For any positive divisor
$r$ of $D$, each residue class of indices modulo $r$ has an adjacent
pair of different output residues along its first $D/r$ comparisons.
Consequently each length-$D$ window contains at least $r$ indices
whose output residues change under the shift by $r$.
[Lean proofs](LuckyPeriods.lean) · [Axiom report](check-LuckyPeriods.log)

At the next stage, a preceding translation of length $D$ and stride $L$
give the shorter antiperiod $(L-1)D/\gcd(L,D)$. The output increment
is multiplied by $L/\gcd(L,D)$, which is odd. Starting with length one,
the resulting stage $k$ antiperiod is divisible by $2^k$.
For example, the third stage has the exact translation
$s_3(i+32)=s_3(i)+126$. Lean also proves at least $2^m$ mismatches
in each shorter antiperiod window under every dyadic shift $2^m$
with $m\le k$. [Lean proofs](LuckyPeriods.lean)
