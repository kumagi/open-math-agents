# Least witnesses for A248197 through n = 200,000

Write $P_k$ for the $k$-th prime with $P_1=2$, and $Q_k=P_{P_k}$.
For every $1\le n\le200{,}000$, an exhaustive search gives the least
positive $m$ such that $m+n$ divides $Q_m+Q_n$. For each $n>2$ in this
range, the least witness is strictly below $n(n-1)$. The results for
the first 10,000 indices agree with Zhi-Wei Sun's published table.
The unbounded existence and upper bound remain open.
[OEIS A248197](https://oeis.org/A248197) ·
[Registered statement](https://lefttosolve.com/p/oeis-a248197)

The largest witness in the verified range is $m=135{,}368{,}634$ at
$n=165{,}930$. The two double primes are $66{,}917{,}315{,}723$
and $36{,}758{,}893$, with quotient 494. For $n>100$ the largest
observed ratio $m/[n(n-1)]$ is Sun's example at $n=2479$.
The columns of *witnesses200000.tsv* are $n,m$ and the exact
quotient.

## Exact search

Two segmented prime sieves generate the increasing stream of
$Q_m$. The first sieve gives the ranks $P_m$. The second visits
each rank in turn and records its prime value. The initial run
tests all $m$ up to 20,000,000 and leaves 12 indices unresolved.
A second run recreates the entire stored prefix, then continues
the two sieves until those 12 witnesses have been found.

On a block $l\le m\le r$, every possible integer quotient lies
between the ceiling of $(Q_l+Q_n)/(r+n)$ and the floor of
$(Q_r+Q_n)/(l+n)$. This lets the search skip blocks with no
integer quotient. Inside a block that might contain a witness,
it checks the divisibility directly in increasing order.
*BlockSkip.lean* proves the block rejection rule in Lean, and
*Restrictions.lean* proves that the diagonal is possible only
at $n=1$ and that an off-diagonal solution modulus is coprime
to either double prime. These theorems use the standard axioms.

The rank audit independently reconstructs the inner prime as
$\pi(Q_m)$, checks primality of the inner and outer values, and
checks $\pi(\pi(Q_m))=m$. It uses prime counting by quotient
summation, independently of the segmented sieve. Both endpoints
of each of the 12 added pairs passed the rank audit.

```sh
c++ -O3 -std=c++17 -pthread scan.cpp -o scan
c++ -O3 -std=c++17 -pthread tail.cpp -o tail
c++ -O3 -std=c++17 -pthread audit-ranks.cpp -o audit-ranks
./scan table 20000000 double-primes.bin
./scan search double-primes.bin 200000 4 > initial.tsv
awk '$1=="unresolved" {print $2}' initial.tsv > pending.txt
./tail double-primes.bin pending.txt 20000001 200000000 > tail-check.tsv
./audit-ranks double-primes.bin tail-check.tsv > ranks.tsv
diff -u tail-rank-audit.tsv ranks.tsv
python3 join-results.py initial.tsv tail-check.tsv 200000 > combined.tsv
diff -u witnesses200000.tsv combined.tsv
```

The registered prime indexing is one-based. The neighboring A247824
uses single primes and has a separate refutation of its quadratic
bound. [Formal Conjectures statement and refutation attribution](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/247824.lean)

## Lean verifies the first 60 least witnesses

`A248197.first_sixty` establishes the stated divisibility, strict
quadratic bound for (n>2), and minimality for every (1\le n\le60).
The certificate checks the consecutive primes from 2 through the
largest rank needed by the proposed witnesses. It verifies primality
and every gap by structural trial division, then uses the prime-count
identity to interpret the list as the exact sequence `Nat.nth Nat.Prime`.
A second Boolean checker proves both divisibility and exclusion of
all smaller positive witnesses. Both tables are checked with
`decide +kernel`. The final theorem uses only the standard axioms.

Use the Formal Conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1 and
its Mathlib cache. Set `sources` to this research directory and run
the following from that checkout.

```sh
build=$(mktemp -d)
cp "$sources/"*.lean "$build/"
python3 "$sources/generate-lean.py" "$sources/witnesses200000.tsv" 60 "$build/PrimeData.lean"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for file in PrimeTable Restrictions PrimeData Bounded CertPrimes CertRows Result; do
  lake env lean --root="$build" -o "$build/$file.olean" "$build/$file.lean"
done
```
