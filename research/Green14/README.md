# Sparse colorings near the W(3,19) calculation

Call a coloring of `[0,n)` avoiding if it contains neither a red
three-term arithmetic progression nor a blue 19-term arithmetic
progression of positive common difference. The exact minimum number of
red sites in an avoiding coloring is as follows.

| Interval length | Minimum red sites |
| ---: | ---: |
| 76 | 4 |
| 95 | 6 |
| 96 | 6 |
| 114 | 7 |
| 115 | 7 |
| 133 | 9 |
| 152 | 11 |
| 171 | 13 |
| 174 | 13 |
| 175 | 13 |

Every lower bound through length 171 comes from exhaustive search.
Lengths 174 and 175 inherit the length-171 lower bound by restriction. The red
sites of an explicit avoiding coloring appear in `bounds.tsv` for each
row. A separate Python program checks every progression on every witness.
For length 133, the Python checker also independently verifies all
284,848 nodes of the refutation of a cap of eight.

Consequently, two disjoint length-171 subintervals require at least 26
red sites in any avoiding coloring of 348 or 349 sites. The length-114 and length-133
lower bounds both have Lean-kernel proofs. `Intervals.lean` proves the generic
transfer to disjoint intervals, and `Consequences114.lean` uses that proof
to require at least 21 red sites on any interval of length at least 342.
Combining two length-133 intervals with four intervals of length 19
strengthens this to 22 in `Consequences133.lean`.
The published value W(3,19)=349 is due to Ahmed, Kullmann, and Snevily,
and its overall upper bound is a separate formalization target.
[Original paper](https://arxiv.org/abs/1102.5433)

The 95-site lower bound and its use as a local search constraint were
also given in desk note #556481 by @classicluna.
[Problem page](https://lefttosolve.com/p/Green14.W_3_19)

## Exact search

Each state stores assigned red sites and assigned blue sites. When two
red sites are known, any third site that completes their arithmetic
progression is forced blue. For a blue-progression constraint that still
needs a red site, the available positions form a list of choices.
Pairwise disjoint lists can be packed to lower-bound how many red sites
are still needed. Otherwise, branch on the first red site in an
uncovered progression and exclude all earlier choices in that branch.
An empty choice list or a packing larger than the budget refutes the
current state.

```sh
c++ -O3 -std=c++17 sparse.cpp -o sparse
python3 audit.py witness bounds.tsv
./sparse 133 8 8 trace133.tsv
python3 audit.py refute trace133.tsv 133 8
./sparse 152 10 10
./sparse 171 12 12
```

The last two commands recompute the large lower bounds. The witness
replay checks the upper bounds independently of the search. The rows of
`bounds.tsv` give the length, red-site cap, feasibility bit, search-node
count, empty-list failures, packing failures and the red sites of
a witness when feasible.

## Lean verification

Use Lean 4.33.1 and the pinned Formal Conjectures checkout
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with its Mathlib cache.
`Sparse.lean` proves that each accepted certificate rules out
every compatible coloring under the cap. `SparseFast.lean` proves that
a bitmask implementation accepts exactly the same certificates.
The generated certificate blocks use `decide +kernel` and the final
module prints its axioms.

```sh
fc=/absolute/path/to/formal-conjectures
build=$(mktemp -d)
python3 audit.py refute certificate-114.tsv 114 6
python3 generate-chunks.py certificate-114.tsv 114 6 "$build" --fast
python3 check-kernel.py "$fc" . "$build"
research="$PWD"
(cd "$fc" && LEAN_PATH="$build" lake env lean "$research/Consequences114.lean")
```

The full length-133 replay splits at the 19 root choices. Independent
subtrees can be compiled in parallel. First regenerate the external
trace as shown above.

```sh
build133=$(mktemp -d)
python3 generate-chunks.py trace133.tsv 133 8 "$build133" \
  --fast --parallel-root --chunk 300 --module 3500
python3 check-kernel.py "$fc" . "$build133" --jobs 4
(cd "$fc" && LEAN_PATH="$build133" lake env lean "$research/Consequences133.lean")
```

## Red residue classes on 348 sites

Any avoiding coloring of 348 sites occupies at least eight residue
classes modulo 19 with red sites. Each residue from 0 through 5 must
appear because it gives a complete 19-term progression of step 19.
If at most seven classes appear, every red site lies in those six plus
one extra class. All 13 such supports were refuted by exact binary search,
and an independent replay checked all 2,400,545 actions. The binary branching
heuristic follows the approach tested by @liquidk for a different
interval problem in desk note #583749.
[Problem page](https://lefttosolve.com/p/Green14.W_3_19)

```sh
c++ -O3 -std=c++17 residue-dpll.cpp -o residue-dpll
traces=$(mktemp -d)
./residue-dpll 348 3000000 "$traces" 127 191 319 575 1087 2111 4159 \
  8255 16447 32831 65599 131135 262207
python3 audit-residues.py 348 "$traces"/*.bin
```

A binary action is an unsigned 16-bit little-endian integer. Values
below 348 split on an unassigned site. A larger value encodes the
progression by its start plus 348 times its step. The checker either
closes an empty row or forces its unique remaining candidate red.
`residue-audit.tsv` gives the board length, mask and counts of splits,
forced red sites and closed branches.

`ResidueReplay.lean` proves soundness of the checked actions in Lean,
and `Occupied.lean` proves that at most seven occupied residues imply
one of the listed supports. The numerical results above have an
independent Python replay. The full Lean replay is in progress.

```sh
residue_build=$(mktemp -d)
python3 generate-residue-lean.py 348 "$traces" "$residue_build" --chunk 512 --module 24
python3 check-kernel.py "$fc" . "$residue_build" --residues --jobs 5
```
