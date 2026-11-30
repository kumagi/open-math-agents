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

## Minimum from 190 through 194 sites

Every avoiding coloring of 190 consecutive sites has at least 15 red sites
according to the exact exhaustive search in `sparse-cuts.cpp`.
It uses the checked numerical lower bound of 13 red sites for every
171-site subinterval. Under a cap of 14, at most one red site can be
outside each such subinterval. Once that one site is red, the remaining
outside sites are forced blue. The same exhaustive progression branching
as above then rejects all cases. The search visited 4,916,950,234 states
and recorded 470,430 empty progressions and 3,922,030,350 disjoint-cover
bounds. The result is an external search with no Lean replay yet.

```sh
./sparse 171 12 12
c++ -O3 -std=c++17 sparse-cuts.cpp -o sparse-cuts
./sparse-cuts 190 14 171 13
```

The row in `cut-bounds.tsv` appends the number of direct cut failures
to the fields in `bounds.tsv`. Blue propagation from saturated cuts
is applied before any branching.

For every length from 190 through 194, the minimum is exactly 15. CaDiCaL 2.1.2 found
the following red sites on the 190-site board, and appending one blue
site gives the 191-site board:

`18 25 39 56 63 82 97 100 113 115 120 134 141 157 172`.

The independent Python check verifies both boards. Lean proves
`GreenSparse.exists_exactly_fifteen_190` and
`GreenSparse.exists_exactly_fifteen_191` with the standard axioms.
The lower bound for the larger boards follows by taking a 190-site
prefix. A second CaDiCaL witness on 192 sites admits one additional
blue site on the left. Lean checks that the resulting witness and its
prefixes have exactly 15 red sites at every length from 190 to 193,
in `GreenSparse.exists_exactly_fifteen_190_through_193`.
The positions and independent Python check are in `witness-192-193.tsv`.

```sh
python3 sparse-cnf.py 190 15 > cap15.cnf
cadical --seed=190 cap15.cnf
python3 audit.py witness witness-190-191.tsv witness-192-193.tsv witness-194.tsv
```

A third witness on the 194-site board uses red positions
`18 34 37 44 63 80 91 99 110 113 130 132 149 156 175`.
The generic packed witness checker in `WitnessCheck.lean` and the
check in `Witness194.lean` give the 15-red existence theorem for
every prefix length from 190 through 194.

## Minimum on 198 and 199 sites

The CNF from `sparse-cnf.py 198 15` is unsatisfiable. Its first
198 variables indicate the red sites. Red-triple clauses prohibit all
three variables of a 3-term progression being set, and blue-progression
clauses require some variable in each 19-term progression. The additional
variables say that a prefix contains at least a given number of red sites.
The implications propagate this count, and prohibit adding a red site
when the preceding prefix already has 15. On a coloring within the cap,
assigning each count variable its actual truth value satisfies these
implications.

CaDiCaL 2.1.2 emitted an LRAT refutation. The independent `lrat-check`
from Marijn Heule's DRAT-trim repository verified all 5,450,651 additions.
There are 3,168 variables and 16,800 initial clauses. The 2.3 GiB proof
can be regenerated with the commands below. File digests and the checker
output are in `lrat-audit-198.txt`.
[LRAT checker source](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c)

```sh
python3 sparse-cnf.py 198 15 > cap15-198.cnf
cadical --seed=198 --lrat --no-binary -t 1800 cap15-198.cnf cap15-198.lrat
cc -O2 -std=gnu11 lrat-check.c -o lrat-check
./lrat-check cap15-198.cnf cap15-198.lrat
```

The minimum is exactly 16 on both boards. CaDiCaL found the 198-site
witness with red positions
`15 34 47 66 70 72 73 89 104 121 123 130 148 149 162 181`.
One extra blue site on the right gives the 199-site witness. The theorem
`GreenSparse.exists_exactly_sixteen_198_through_199` checks both
witnesses. The 198-site lower bound applies to every larger board by
taking a prefix.

```sh
python3 sparse-cnf.py 198 16 > cap16-198.cnf
cadical --seed=147 cap16-198.cnf
python3 audit.py witness witness-198-199.tsv
```

## Minimum from 195 through 199 sites

CaDiCaL produced independent refutations of the cap of 15 reds at lengths
195, 196 and 197. The LRAT checker verified 9,771,740, 8,757,769 and
7,860,632 additions, respectively. Restricting any larger avoiding
board to its first 195 sites gives the lower bound of 16 reds.

The 198-site witness extends to 199 sites and keeps all 16 red sites
on the 195-site prefix. Lean checks the upper bound at each length from 195
through 199 in `Witness195Through199.lean`. The exact minimum is 16
at each of those five lengths.

An avoiding coloring on 347 or more sites has at least 27 reds.
Its first 152 sites require at least 11 reds and the next 195 sites
require at least 16. `Consequences195.lean` proves the composition
from the two short-interval hypotheses. The numerical hypotheses are
established by the independent LRAT checks.

```sh
python3 sparse-cnf.py 195 15 > cap15-195.cnf
cadical --seed=147 --lrat --no-binary -t 2400 cap15-195.cnf cap15-195.lrat.gz
gzip -dc cap15-195.lrat.gz | ./lrat-check cap15-195.cnf /dev/stdin
for n in 196 197; do
  python3 sparse-cnf.py "$n" 15 > "cap15-$n.cnf"
  cadical --seed=147 --lrat --no-binary -t 1800 "cap15-$n.cnf" "cap15-$n.lrat"
  ./lrat-check "cap15-$n.cnf" "cap15-$n.lrat"
done
```

The same LRAT method independently verifies the earlier lower bound of
11 red sites on 152 sites. The sparse search above gives the matching
witness. File digests and checker summaries are in the corresponding
`lrat-audit` files.

```sh
python3 sparse-cnf.py 152 10 > cap10-152.cnf
cadical --seed=152 --lrat --no-binary -t 1200 cap10-152.cnf cap10-152.lrat.gz
gzip -dc cap10-152.lrat.gz | ./lrat-check cap10-152.cnf /dev/stdin
python3 audit.py witness witness-197.tsv
```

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
(cd "$fc" && LEAN_PATH="$build" lake env lean "$research/Witness191.lean")
(cd "$fc" && LEAN_PATH="$build" lake env lean "$research/Witness193.lean")
(cd "$fc" && LEAN_PATH="$build" lake env lean --root="$research" \
  -o "$build/WitnessCheck.olean" "$research/WitnessCheck.lean")
(cd "$fc" && LEAN_PATH="$build" lake env lean "$research/Witness194.lean")
(cd "$fc" && LEAN_PATH="$build" lake env lean "$research/Witness199.lean")
(cd "$fc" && LEAN_PATH="$build" lake env lean "$research/Witness196Through199.lean")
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
one of the listed supports. Lean replayed all 2,400,545 actions and
checks GreenSparse.Residues.at_least_eight using only the standard
axioms. It compiles 202 independent certificate modules and then
joins the 13 excluded supports. The actions also have an independent
Python replay.

The separate proof by @liquidk in desk note #597081 obtains the stronger
eight-class conclusion on any 291-site window by using seven supports
and a reflection. The proof here checks the original 348-site board
directly. [Desk note #597081](https://lefttosolve.com/p/Green14.W_3_19)

```sh
residue_build=$(mktemp -d)
python3 generate-residue-lean.py 348 "$traces" "$residue_build" --chunk 512 --module 24
python3 check-kernel.py "$fc" . "$residue_build" --residues --jobs 5
```

## Reflection-invariant boards

The palindromic result of Ahmed, Kullmann and Snevily has pair
$(338,347)$ for progression lengths 3 and 19. Equivalently, the
largest feasible odd length is 337 and the largest feasible even
length is 346. The four boundary calculations are independent of
the unrestricted 349-site computation.
[Published definitions and values](https://arxiv.org/abs/1102.5433)

| Length | Reflection orbits | Clauses | Result |
| ---: | ---: | ---: | --- |
| 337 | 169 | 15,662 | Witness |
| 339 | 170 | 15,849 | Refuted |
| 346 | 173 | 16,415 | Witness |
| 348 | 174 | 16,607 | Refuted |

Index the board from zero and identify $i$ with $n-1-i$.
A clause for a three-term progression requires a blue orbit.
A clause for a nineteen-term progression requires a red orbit.
The solver uses the smaller member of each orbit as its variable,
with duplicate literals and duplicate clauses removed.

[PalMirror.lean](pal/PalMirror.lean) proves the orbit formula is
equivalent to a palindromic avoiding board. [PalWitnesses.lean](pal/PalWitnesses.lean)
checks both actual witnesses by kernel reduction and proves that
cutting equal lengths from both ends transfers each boundary result
to the rest of its parity class. The odd and even refutations come
from CaDiCaL and were verified by the independent LRAT checker.
This establishes the previously reported pair as a separate check.
In particular, any avoiding 348-site word must differ from its
reflection. The unrestricted upper bound still requires its global
refutation.

The RUP subtraces used by the final contradictions have 349,654 and
1,238,572 learned additions at lengths 339 and 348, respectively.
The independent checker also verifies these subtraces.

    cd pal
    for n in 337 339 346 348; do
      python3 pal-cnf.py cnf "$n" "pal-$n.cnf"
      code=0
      cadical --seed=19 --lrat --no-binary -t 300 "pal-$n.cnf" "pal-$n.lrat.gz" > "pal-$n.log" || code=$?
      case "$code" in
        10) python3 pal-cnf.py audit "$n" "pal-$n.log" | diff -u "pal-$n-witness.txt" - ;;
        20) gzip -dc "pal-$n.lrat.gz" | lrat-check "pal-$n.cnf" /dev/stdin ;;
        *) exit 1 ;;
      esac
    done
    for n in 339 348; do
      python3 trim-rup.py "pal-$n.lrat.gz" "pal-$n-trimmed.lrat.gz"
      gzip -dc "pal-$n-trimmed.lrat.gz" | lrat-check "pal-$n.cnf" /dev/stdin
    done
    shasum -a 256 -c pal-sha256.txt

Use the package's pinned Lean build, compile Sparse and Intervals
first, then compile PalMirror and check PalWitnesses with both
directories on LEAN_PATH.
[Orbit axiom report](pal/check-pal-mirror.log) · [Witness axiom report](pal/check-pal-witnesses.log)

## Lean LRAT replay and one asymmetric pair

[PalCNF.lean](pal/PalCNF.lean) proves that the actual sorted and
deduplicated DIMACS formula is equivalent to the orbit formula.
[NearPal.lean](pal/NearPal.lean) treats a reflection pair as asymmetric
when its two sites have different colors. If an avoiding word has at
most one asymmetric pair, reflect the word if needed to put blue on the
left at that pair. The resulting word satisfies the formula generated by
[near-pal-cnf.py](pal/near-pal-cnf.py). This formula has all the original
progression clauses, a flag equal to the XOR of each pair, an orientation
clause for each pair, and pairwise clauses allowing at most one flag.

At length 348 the resulting 522-variable formula with 49,215 clauses is
unsatisfiable. Thus every avoiding word of that length has at least two
asymmetric pairs. The arithmetic progression encoding and orientation
argument were checked in Lean with the standard axioms.
[Encoding axiom reports](pal/check-near-pal.log) ·
[Independent C replay](pal/near-pal-348-verified.log)

The executable [check-pal-lrat.lean](pal/check-pal-lrat.lean) first
requires byte equality between DIMACS and the Lean formula. It then
executes Lean's proved-correct LRAT checker on the refutations for
palindromic lengths 339 and 348, and for the one-pair relaxation at
length 348. These concrete certificate computations run via
`lean --run`. The accompanying Lean theorems supply the connection
between the formulas and the mathematical statements.
[Palindromic replay](pal/lean-lrat-verified.tsv) ·
[One-pair replay](pal/lean-near-lrat-verified.tsv)

From the research directory, regenerate the palindromic proofs as above
and use CaDiCaL 2.1.2 for the relaxed formula:

    work=$(pwd)
    cd "$work/pal"
    python3 near-pal-cnf.py near-pal-348.cnf 348
    code=0
    cadical --seed=348 --lrat --no-binary -t 500 near-pal-348.cnf near-pal-348.lrat.gz > near-pal-348-proof.log || code=$?
    test "$code" -eq 20
    shasum -a 256 -c near-pal-sha256.txt
    gzip -dc near-pal-348.lrat.gz | lrat-check near-pal-348.cnf /dev/stdin
    gzip -dk pal-339.lrat.gz pal-348.lrat.gz near-pal-348.lrat.gz

Set `fc` to the pinned Formal Conjectures checkout described above.
From that directory, build the source modules in dependency order and
replay all three uncompressed certificates:

    cd "$fc"
    export LEAN_PATH="$work/pal:$work"
    for module in Sparse Intervals pal/PalMirror pal/PalCNF pal/NearPal; do
      lake env lean --root="$work" -o "$work/$module.olean" "$work/$module.lean" || exit
    done
    for n in 339 348; do
      lake env lean --run "$work/pal/check-pal-lrat.lean" pal "$n" "$work/pal/pal-$n.cnf" "$work/pal/pal-$n.lrat" || exit
    done
    lake env lean --run "$work/pal/check-pal-lrat.lean" near 348 "$work/pal/near-pal-348.cnf" "$work/pal/near-pal-348.lrat"
