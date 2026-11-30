# Four-cycles one edge above the extremal number at small orders

Let $h(n)$ be the minimum number of unlabelled four-cycles in an $n$-vertex graph with
$\operatorname{ex}(n,C_4)+1$ edges. The Afzaly–McKay catalogue supplies the extremal numbers
through order 40 and all isomorphism types of extremizers at orders 4–37.

The computation checks 38,415 single-edge extensions of the 166 extremizers at the complete
orders. It also checks 13,645 extensions from the 23 extremizers listed at orders 38–40. It gives
the following results using the catalogue's extremal numbers and completeness claims.

- Among orders 4–38, $h(n)=1$ holds precisely for
  $n=4,6,7,8,9,10,11,22,24,32,33,38$. At order 38 the partial list suffices because it supplies
  a witness. The first witness uses row 11 of the order-38 file and adds edge `(16, 25)`
  with zero-based vertex labels. Its unique cycle has vertices (16,25,5,34) in cyclic order.
- $h(n)=2$ for $n=5,12,13,14,15,16,19,25,26,36,37$. Each order has a complete list,
  with minimum extension count two.
- At the other complete orders (17,18,20,21,23,27,28,29,30,31,34,35), the audit gives
  $2\le h(n)\le m_n$, where $m_n$ is the minimum extension count in the table. A graph
  attaining $h(n)<m_n$ would have no edge common to all of its four-cycles. At orders 39
  and 40, the sampled extensions give $1\le h(n)\le 4$.

To see why the classification at one copy is exact, delete any edge of the unique cycle
from a graph with $\operatorname{ex}(n,C_4)+1$ edges. The result is a $C_4$-free
extremizer. Conversely, adding the missing edge $uv$ to an extremizer creates one
cycle for each three-edge path from $u$ to $v$. The script cross-checks every
extension count by summing $\binom{|N(a)\cap N(b)|}{2}$ over unordered vertex pairs
$\{a,b\}$ and dividing by two, since every cycle has two pairs of opposite vertices.

## Certificates in Lean

`Certificates.lean` verifies the exact edge counts and exact one-copy counts for
the witnesses at orders 24, 32, 33 and 38. It uses the same `Set.ncard` of graph
subgraphs up to the indicated isomorphism as the target variant. For each witness,
the two diagonals of the unique cycle are the only vertex pairs with more than one
common neighbor. The generic certificate proof shows that every embedded cycle then
has the same vertices and adjacency relation. Existence is checked by an explicit
injective graph homomorphism.

The extremal numbers are inputs to the statements about exceeding the threshold.
In particular, `threshold_lower_bound` takes the catalogue's equality
$\operatorname{ex}(38,C_4)=117$ and proves that any eventual two-copy threshold is at
least 39. The result is finite. It leaves open whether there exists an eventual
threshold. Kernel decisions use `decide +kernel`. The audited theorems depend only
on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

Run from this directory with Python 3.10 or later.

```sh
base=https://users.cecs.anu.edu.au/~bdm/data/extremal
curl -fsS "$base/c4_all.tar.gz" -o c4_all.tar.gz
for order_size in 38e117 39e122 40e127; do
  curl -fsS "$base/c4_n$order_size.some.s6" -o "c4_n$order_size.some.s6"
done
python3 scan_catalog.py c4_all.tar.gz reproduced.json --samples . > reproduced.tsv
diff -u catalogue-scan.tsv reproduced.tsv
diff -u witnesses.json reproduced.json
```

The input digests are pinned in the script. The two optional files above order 38
supply upper bounds on $h(n)$ via the listed graphs. Each witness in the JSON
is given by an extremizer's row masks and the two endpoints of an added edge.

To check the Lean file, use Lean 4.33.1 and the Formal Conjectures revision
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Run the following in that checkout
with the absolute path to the certificate file.

```sh
lake build 'FormalConjectures.ErdosProblems.«60»'
lake env lean /absolute/path/to/Certificates.lean
```

## One-vertex construction

`TripleExtension.lean` checks a special case of the vertex-splitting construction
in [He, Ma and Yang, Proposition 10.3 of v1](https://arxiv.org/pdf/1912.00986v1).
It keeps an entire four-cycle-free base graph and attaches one vertex to a wedge.
The two edges of the wedge must lie in no triangle. The construction adds three
edges and has exactly one four-cycle, formed by the wedge and the new vertex.
The proof checks both existence and uniqueness under these local hypotheses.

If the extremal number at the new order is at most the old edge count plus two,
the constructed graph exceeds the threshold. The Lean theorem
`eventual_two_copies_fails` proves that unbounded orders meeting these conditions
would refute the eventual two-copy bound. The required asymptotic extremal-number
bound is a hypothesis.

## Polarity graphs in characteristic two

`Polarity.lean` constructs the orthogonal polarity graph using one-dimensional
subspaces of a three-dimensional vector space over a finite field of characteristic two.
Its bilinear form is the sum of the two cross terms in the first two coordinates
and the product in the third coordinate. Each pair of distinct points has at
most one common neighbor because the orthogonal complement of their span has
dimension one. The graph has $q^2+q+1$ vertices and $q(q+1)^2/2$ edges. The
proof counts the $q+1$ absolute points separately in the degree sum. It also
checks that the point of $(1,0,0)$ lies on two edges that are in no triangle.

For each $q=2^k$ with $k$ positive, attaching the new vertex along only one of
the two edges proves the lower bound $q(q+1)^2/2+2$ on the extremal number at
order $q^2+q+2$. Attaching it to the three vertices makes one four-cycle and
adds three edges. The Lean theorem `neg_two_copies_of_cofinal_bound` shows that
the matching extremal upper bound for unboundedly many exponents $k$ would
refute the eventual two-copy conjecture. The matching upper bound is the
remaining hypothesis, corresponding to Conjecture 10.2 in version 1 of He,
Ma and Yang's preprint.

To check the modules in the pinned Formal Conjectures environment, compile
`Certificates.lean` into a scratch directory and add it to the Lean search path.

```sh
catalogue_dir=/absolute/path/to/Catalogue
module_dir=$(mktemp -d)
lake env lean --root="$catalogue_dir" -o "$module_dir/Certificates.olean" "$catalogue_dir/Certificates.lean"
lake env sh -c '
  set -e
  export LEAN_PATH="$1:$LEAN_PATH"
  lean --root="$2" -o "$1/TripleExtension.olean" "$2/TripleExtension.lean"
  lean --root="$2" "$2/Polarity.lean"
' _ "$module_dir" "$catalogue_dir"
```

## Sources

- [Afzaly and McKay, Extremal Graphs and Turán Numbers](https://users.cecs.anu.edu.au/~bdm/data/extremal.html)
- [McKay, graph6 and sparse6 formats](https://users.cecs.anu.edu.au/~bdm/data/formats.txt)
- [Qiao and Zhan, Theorem 5 on orders 6–13](https://arxiv.org/abs/2001.11723)
- [He, Ma and Yang, Some extremal results on 4-cycles](https://arxiv.org/abs/1912.00986)
- [Erdős Problem 60](https://www.erdosproblems.com/60). The finite deletion argument is also
  the starting point of the [lefttosolve R1 reduction](https://github.com/lefttosolve2/open-math-agents/blob/528f38f78a24a16b211dc1bb4b27fe3e1b376221/reductions/Erdos60.erdos_60.variants.two_copies.R1.lean).
