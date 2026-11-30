# A238585 and its four sibling conjectures

The five Lean targets in the [A238585 module](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/OEIS/%C2%AB238585%C2%BB/)
all hold for every applicable index up to 10,000,000 by exact computation.
The ten-millionth prime is 179,424,673. In this range, the only indices with
`a(n)=1` are the twelve in the [OEIS entry](https://oeis.org/A238585):
4, 5, 7, 10, 11, 12, 19, 21, 22, 31, 42, and 44.
The sequence and the related sum-of-squares question occur in
[Conjecture 3.11 of Zhi-Wei Sun](https://arxiv.org/abs/1402.6641).
The [existing Lean result for the twelve listed indices](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA238585.conjecture_2.R1.H1.lean)
checks the finite implication.

## A fixed candidate cutoff fails infinitely often

`barrier.lean` proves that for every cutoff B there are arbitrarily large
indices n at which every i ≤ B fails all four primality tests used by
the five targets. Write P for the nth prime and q for the ith prime.
Choose P congruent to one modulo the product of
q(q+2)((q−1)²+1) over the prescribed indices.
The four candidates q²+(P−1)², P²+(q−1)², q+P+1, and q²+P²−1 then
have proper divisors q, (q−1)²+1, q+2, and q, respectively.
Mathlib supplies arbitrarily large primes congruent to one modulo any
positive integer. The Lean result uses only the standard axioms.

The conclusion applies even if all integer indices i up to B are allowed.
In the targets, i must itself be prime. The unrestricted conjectures
remain open.

## Reproducing the finite scan

The scan enumerates n in order using an Eratosthenes sieve for prime
indices and prime values. At each n it stops searching a given formula
once the requisite number of witnesses is found, or once all prime
indices i<n are exhausted. The first formula needs at most two hits to
classify its count as zero, one, or at least two. The other formulas
need one hit. Candidate primality uses the
[deterministic twelve-base bound of Sorenson and Webster](https://doi.org/10.1090/mcom/3134).
All candidate integers fit in 64 bits. The independent Python check
enumerates all candidates through index 500 and uses a second sieve to
test their primality.

```sh
c++ -O3 -std=c++17 scan.cpp -o scan
./scan 500 --rows > small.tsv
diff -u rows-500.tsv small.tsv
python3 audit-small.py small.tsv
./scan 1000000 > replay.tsv
diff -u scan-1m.tsv replay.tsv
./scan 10000000 > replay-10m.tsv
diff -u scan-10m.tsv replay-10m.tsv
```

The `complete` row gives the final index, its prime value, and the number
of failures of the five conjectures in order. Each `search` row gives the
formula index, number of primality tests, largest witness index needed
to reach the target count, and the corresponding n.

The proof was checked in Lean 4.33.1 with Formal Conjectures pinned at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Run from that checkout.

```sh
lake build 'FormalConjectures.OEIS.«238585»'
lake env lean /absolute/path/to/barrier.lean
```
